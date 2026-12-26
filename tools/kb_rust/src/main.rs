use std::cmp::Ordering;
use std::env;
use std::io::Write;
use std::time::Instant;

const A: u8 = 0;
const AI: u8 = 1;
const B: u8 = 2;
const BI: u8 = 3;

#[inline]
fn inv(g: u8) -> u8 {
    g ^ 1
}

fn word_inv(w: &[u8]) -> Vec<u8> {
    w.iter().rev().map(|&x| inv(x)).collect()
}

fn word_pow(w: &[u8], e: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(w.len() * e);
    for _ in 0..e {
        out.extend_from_slice(w);
    }
    out
}

fn comm(x: &[u8], y: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(2 * (x.len() + y.len()));
    out.extend_from_slice(x);
    out.extend_from_slice(y);
    out.extend_from_slice(&word_inv(x));
    out.extend_from_slice(&word_inv(y));
    out
}

fn free_reduced_words(max_len: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let alphabet = [A, AI, B, BI];
    let mut cur: Vec<Vec<u8>> = vec![vec![]];
    for _len in 1..=max_len {
        let mut next = Vec::new();
        for w in &cur {
            for &g in &alphabet {
                if let Some(&last) = w.last() {
                    if last == inv(g) {
                        continue;
                    }
                }
                let mut nw = w.clone();
                nw.push(g);
                out.push(nw.clone());
                next.push(nw);
            }
        }
        cur = next;
    }
    out
}

#[derive(Clone, Copy)]
enum TermOrder {
    Shortlex,
    InvShortlex,
    Weighted,
}

fn cmp_words(u: &[u8], v: &[u8], order: TermOrder) -> Ordering {
    match order {
        TermOrder::Shortlex => u.len().cmp(&v.len()).then_with(|| u.cmp(v)),
        TermOrder::InvShortlex => u.len().cmp(&v.len()).then_with(|| {
            let ru: Vec<u8> = u.iter().map(|&x| 3 - x).collect();
            let rv: Vec<u8> = v.iter().map(|&x| 3 - x).collect();
            ru.cmp(&rv)
        }),
        TermOrder::Weighted => {
            let wu: usize = u.iter().map(|&x| if x >= 2 { 2 } else { 1 }).sum();
            let wv: usize = v.iter().map(|&x| if x >= 2 { 2 } else { 1 }).sum();
            wu.cmp(&wv).then_with(|| u.len().cmp(&v.len())).then_with(|| u.cmp(v))
        }
    }
}

#[derive(Clone)]
struct Rule {
    lhs: Vec<u8>,
    rhs: Vec<u8>,
    alive: bool,
}

struct KB {
    order: TermOrder,
    policy: String,
    rules: Vec<Rule>,
    rules_created: usize,
    pairs_processed: usize,
    max_rules: usize,
    max_rule_len: usize,
    max_steps: usize,
    observed_max_len: usize,
}

impl KB {
    fn new(order: TermOrder, policy: String, max_rules: usize, max_rule_len: usize, max_steps: usize) -> Self {
        Self {
            order,
            policy,
            rules: Vec::new(),
            rules_created: 0,
            pairs_processed: 0,
            max_rules,
            max_rule_len,
            max_steps,
            observed_max_len: 0,
        }
    }

    fn rewrite(&self, w: &[u8]) -> Vec<u8> {
        let mut cur = w.to_vec();
        let mut changed = true;
        let mut guard = 0usize;
        while changed && guard < 10000 {
            changed = false;
            guard += 1;
            for r in &self.rules {
                if !r.alive || r.lhs.is_empty() || r.lhs.len() > cur.len() {
                    continue;
                }
                if let Some(pos) = cur.windows(r.lhs.len()).position(|win| win == r.lhs.as_slice()) {
                    let mut next = Vec::with_capacity(cur.len() - r.lhs.len() + r.rhs.len());
                    next.extend_from_slice(&cur[..pos]);
                    next.extend_from_slice(&r.rhs);
                    next.extend_from_slice(&cur[pos + r.lhs.len()..]);
                    cur = next;
                    changed = true;
                    break;
                }
            }
        }
        cur
    }

    fn add_equation(&mut self, u: &[u8], v: &[u8]) -> bool {
        let ru = self.rewrite(u);
        let rv = self.rewrite(v);
        if ru == rv {
            return true;
        }
        let (lhs, rhs) = match cmp_words(&ru, &rv, self.order) {
            Ordering::Greater => (ru, rv),
            Ordering::Less => (rv, ru),
            Ordering::Equal => return true,
        };
        if lhs.len() > self.max_rule_len {
            return false;
        }
        let active = self.rules.iter().filter(|r| r.alive).count();
        if active >= self.max_rules {
            return false;
        }
        if lhs.len() > self.observed_max_len {
            self.observed_max_len = lhs.len();
        }
        self.rules.push(Rule { lhs, rhs, alive: true });
        self.rules_created += 1;
        true
    }

    fn interreduce(&mut self) -> bool {
        let mut pending: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
        for i in 0..self.rules.len() {
            if !self.rules[i].alive {
                continue;
            }
            let lhs = self.rules[i].lhs.clone();
            let rhs = self.rules[i].rhs.clone();
            self.rules[i].alive = false;
            let nl = self.rewrite(&lhs);
            let nr = self.rewrite(&rhs);
            if nl == lhs && nr == rhs {
                self.rules[i].alive = true;
            } else if nl != nr {
                pending.push((nl, nr));
            }
        }
        for (u, v) in pending {
            if !self.add_equation(&u, &v) {
                return false;
            }
        }
        true
    }

    fn collect_overlaps(&self) -> Vec<(Vec<u8>, Vec<u8>)> {
        let mut pairs = Vec::new();
        let active: Vec<&Rule> = self.rules.iter().filter(|r| r.alive).collect();
        for (i, r1) in active.iter().enumerate() {
            for (j, r2) in active.iter().enumerate() {
                if i == j {
                    // Self-overlaps
                    let n = r1.lhs.len();
                    for k in 1..n {
                        if r1.lhs[n - k..] == r1.lhs[..k] {
                            let mut w1 = r1.rhs.clone();
                            w1.extend_from_slice(&r1.lhs[k..]);
                            let mut w2 = r1.lhs[..n - k].to_vec();
                            w2.extend_from_slice(&r1.rhs);
                            pairs.push((w1, w2));
                        }
                    }
                    continue;
                }
                let n1 = r1.lhs.len();
                let n2 = r2.lhs.len();
                let max_k = n1.min(n2);
                for k in 1..max_k {
                    if r1.lhs[n1 - k..] == r2.lhs[..k] {
                        let mut w1 = r1.rhs.clone();
                        w1.extend_from_slice(&r2.lhs[k..]);
                        let mut w2 = r1.lhs[..n1 - k].to_vec();
                        w2.extend_from_slice(&r2.rhs);
                        pairs.push((w1, w2));
                    }
                }
            }
        }
        pairs
    }

    fn pick_pair(&self, pairs: &mut Vec<(Vec<u8>, Vec<u8>)>) -> Option<(Vec<u8>, Vec<u8>)> {
        if pairs.is_empty() {
            return None;
        }
        let idx = match self.policy.as_str() {
            "fifo" => 0,
            "shortest" => pairs
                .iter()
                .enumerate()
                .min_by_key(|(_, (u, v))| u.len() + v.len())
                .map(|(i, _)| i)
                .unwrap_or(0),
            "len_diff" => pairs
                .iter()
                .enumerate()
                .max_by_key(|(_, (u, v))| (u.len() as isize - v.len() as isize).abs())
                .map(|(i, _)| i)
                .unwrap_or(0),
            _ => pairs
                .iter()
                .enumerate()
                .min_by_key(|(_, (u, v))| u.len().max(v.len()))
                .map(|(i, _)| i)
                .unwrap_or(0),
        };
        Some(pairs.swap_remove(idx))
    }

    fn complete(&mut self, ngens: usize, relators: &[Vec<u8>]) -> (bool, f64, &'static str) {
        let t0 = Instant::now();
        // Add free group inverse rules
        for g in 0..ngens {
            let a = (2 * g) as u8;
            let ai = (2 * g + 1) as u8;
            if !self.add_equation(&[a, ai], &[]) || !self.add_equation(&[ai, a], &[]) {
                return (false, t0.elapsed().as_secs_f64(), "Exceeded caps adding inverse rules");
            }
        }
        for r in relators {
            if !self.add_equation(r, &[]) {
                return (false, t0.elapsed().as_secs_f64(), "Exceeded caps adding relator");
            }
        }
        if !self.interreduce() {
            return (false, t0.elapsed().as_secs_f64(), "Exceeded caps during initial interreduction");
        }

        let mut steps = 0usize;
        while steps < self.max_steps {
            let mut pairs = self.collect_overlaps();
            let mut added_any = false;
            while let Some((u, v)) = self.pick_pair(&mut pairs) {
                steps += 1;
                self.pairs_processed += 1;
                let ru = self.rewrite(&u);
                let rv = self.rewrite(&v);
                if ru != rv {
                    if !self.add_equation(&ru, &rv) {
                        return (false, t0.elapsed().as_secs_f64(), "Exceeded rule cap or max_rule_len");
                    }
                    added_any = true;
                    break;
                }
                if steps >= self.max_steps {
                    return (false, t0.elapsed().as_secs_f64(), "Reached max_steps");
                }
            }
            if !added_any {
                return (true, t0.elapsed().as_secs_f64(), "");
            }
            if !self.interreduce() {
                return (false, t0.elapsed().as_secs_f64(), "Exceeded caps during interreduction");
            }
        }
        (false, t0.elapsed().as_secs_f64(), "Reached max_steps")
    }

    fn export_lean(&self, path: &str, mod_name: &str) -> std::io::Result<()> {
        let active: Vec<&Rule> = self.rules.iter().filter(|r| r.alive).collect();
        let mut f = std::fs::File::create(path)?;
        writeln!(f, "/- Auto-generated confluent Knuth-Bendix rewriting system for {} ({} rules) -/", mod_name, active.len())?;
        writeln!(f, "namespace KBCert_{}", mod_name)?;
        writeln!(f, "")?;
        writeln!(f, "def rules : List (List Nat × List Nat) := [")?;
        for (i, r) in active.iter().enumerate() {
            let comma = if i + 1 < active.len() { "," } else { "" };
            let lhs_s = r.lhs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ");
            let rhs_s = r.rhs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ");
            writeln!(f, "  ([{}], [{}]){}", lhs_s, rhs_s, comma)?;
        }
        writeln!(f, "]")?;
        writeln!(f, "")?;
        writeln!(f, "def shortlexLt (u v : List Nat) : Bool :=")?;
        writeln!(f, "  u.length < v.length || (u.length == v.length && u < v)")?;
        writeln!(f, "")?;
        writeln!(f, "def allStrictlyReducing : Bool :=")?;
        writeln!(f, "  rules.all (fun (l, r) => shortlexLt r l)")?;
        writeln!(f, "")?;
        writeln!(f, "def numRules : Nat := rules.length")?;
        writeln!(f, "")?;
        writeln!(f, "theorem reducing_valid : allStrictlyReducing = true := by native_decide")?;
        writeln!(f, "")?;
        writeln!(f, "end KBCert_{}", mod_name)?;
        Ok(())
    }
}

fn get_presentation(name: &str) -> Result<(usize, Vec<Vec<u8>>), String> {
    let c = comm(&[A], &[B]);
    let ca = comm(&c, &[A]);
    let cb = comm(&c, &[B]);
    match name {
        "C5" => Ok((1, vec![word_pow(&[A], 5)])),
        "C5xC5" => Ok((2, vec![word_pow(&[A], 5), word_pow(&[B], 5), c])),
        "Heisenberg_F5" => Ok((2, vec![word_pow(&[A], 5), word_pow(&[B], 5), ca, cb])),
        "B25_trunc_L1" => Ok((2, free_reduced_words(1).into_iter().map(|w| word_pow(&w, 5)).collect())),
        "B25_trunc_L2" => Ok((2, free_reduced_words(2).into_iter().map(|w| word_pow(&w, 5)).collect())),
        "B27_trunc_L1" => Ok((2, free_reduced_words(1).into_iter().map(|w| word_pow(&w, 7)).collect())),
        "B25_nilp_class3" => Ok((
            2,
            vec![
                word_pow(&[A], 5),
                word_pow(&[B], 5),
                word_pow(&[A, B], 5),
                word_pow(&[A, BI], 5),
                comm(&ca, &[A]),
                comm(&ca, &[B]),
                comm(&cb, &[A]),
                comm(&cb, &[B]),
            ],
        )),
        _ => Err(format!("Unknown group: {}", name)),
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut group = "C5".to_string();
    let mut order_s = "shortlex".to_string();
    let mut policy = "shortest".to_string();
    let mut max_rules: usize = 200;
    let mut max_rule_len: usize = 24;
    let mut max_steps: usize = 5000;
    let mut export_lean: Option<String> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--group" => { group = args[i + 1].clone(); i += 2; }
            "--order" => { order_s = args[i + 1].clone(); i += 2; }
            "--policy" => { policy = args[i + 1].clone(); i += 2; }
            "--max-rules" => { max_rules = args[i + 1].parse().unwrap(); i += 2; }
            "--max-rule-len" => { max_rule_len = args[i + 1].parse().unwrap(); i += 2; }
            "--max-steps" => { max_steps = args[i + 1].parse().unwrap(); i += 2; }
            "--export-lean" => { export_lean = Some(args[i + 1].clone()); i += 2; }
            other => {
                eprintln!("Unknown arg: {}", other);
                std::process::exit(2);
            }
        }
    }

    let order = match order_s.as_str() {
        "shortlex" => TermOrder::Shortlex,
        "inv_shortlex" => TermOrder::InvShortlex,
        "weighted" => TermOrder::Weighted,
        _ => { eprintln!("Unknown order: {}", order_s); std::process::exit(2); }
    };

    let (ngens, rels) = match get_presentation(&group) {
        Ok(p) => p,
        Err(e) => { eprintln!("{}", e); std::process::exit(2); }
    };

    let mut kb = KB::new(order, policy.clone(), max_rules, max_rule_len, max_steps);
    let (conv, elapsed, notes) = kb.complete(ngens, &rels);
    let active = kb.rules.iter().filter(|r| r.alive).count();
    println!(
        "engine=kb_rust group={} order={} policy={} converged={} active_rules={} rules_created={} pairs_processed={} max_rule_len={} time={:.6}s",
        group, order_s, policy, conv, active, kb.rules_created, kb.pairs_processed, kb.observed_max_len, elapsed
    );
    if !notes.is_empty() {
        println!("notes={}", notes);
    }
    if conv {
        if let Some(path) = export_lean {
            if let Err(e) = kb.export_lean(&path, &group) {
                eprintln!("Failed to export Lean KB cert: {}", e);
                std::process::exit(1);
            }
            println!("exported_lean={}", path);
        }
    } else {
        std::process::exit(1);
    }
}
