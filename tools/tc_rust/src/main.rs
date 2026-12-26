use std::env;
use std::time::Instant;

const A: usize = 0;
const AI: usize = 1;
const B: usize = 2;
const BI: usize = 3;

#[inline]
fn inv_col(col: usize) -> usize {
    col ^ 1
}

fn word_inv(w: &[usize]) -> Vec<usize> {
    w.iter().rev().map(|&x| x ^ 1).collect()
}

fn word_pow(w: &[usize], e: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(w.len() * e);
    for _ in 0..e {
        out.extend_from_slice(w);
    }
    out
}

fn comm(x: &[usize], y: &[usize]) -> Vec<usize> {
    let mut out = Vec::with_capacity(2 * (x.len() + y.len()));
    out.extend_from_slice(x);
    out.extend_from_slice(y);
    out.extend_from_slice(&word_inv(x));
    out.extend_from_slice(&word_inv(y));
    out
}

fn free_reduced_words(max_len: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let alphabet = [A, AI, B, BI];
    let mut cur: Vec<Vec<usize>> = vec![vec![]];
    for _len in 1..=max_len {
        let mut next = Vec::new();
        for w in &cur {
            for &g in &alphabet {
                if let Some(&last) = w.last() {
                    if last == (g ^ 1) {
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

struct ToddCoxeter {
    num_cols: usize,
    relators: Vec<Vec<usize>>,
    subgroup_gens: Vec<Vec<usize>>,
    max_cosets: usize,
    table: Vec<i32>, // flattened: coset * num_cols + col
    parent: Vec<u32>,
    alive: Vec<bool>,
    live_count: usize,
    total_defined: usize,
    max_live: usize,
    coincidences: usize,
    steps: usize,
    coinc_queue: Vec<(usize, usize)>,
}

impl ToddCoxeter {
    fn new(
        num_gens: usize,
        relators: Vec<Vec<usize>>,
        subgroup_gens: Vec<Vec<usize>>,
        max_cosets: usize,
    ) -> Self {
        let num_cols = 2 * num_gens;
        let table = vec![-1i32; num_cols];
        Self {
            num_cols,
            relators: relators.into_iter().filter(|r| !r.is_empty()).collect(),
            subgroup_gens: subgroup_gens.into_iter().filter(|g| !g.is_empty()).collect(),
            max_cosets,
            table,
            parent: vec![0],
            alive: vec![true],
            live_count: 1,
            total_defined: 1,
            max_live: 1,
            coincidences: 0,
            steps: 0,
            coinc_queue: Vec::new(),
        }
    }

    #[inline]
    fn get(&self, c: usize, col: usize) -> i32 {
        self.table[c * self.num_cols + col]
    }

    #[inline]
    fn set(&mut self, c: usize, col: usize, val: i32) {
        self.table[c * self.num_cols + col] = val;
    }

    #[inline]
    fn rep(&mut self, mut c: usize) -> usize {
        let mut r = c;
        while self.parent[r] as usize != r {
            r = self.parent[r] as usize;
        }
        while self.parent[c] as usize != r {
            let nxt = self.parent[c] as usize;
            self.parent[c] = r as u32;
            c = nxt;
        }
        r
    }

    fn define(&mut self, c: usize, col: usize) -> Option<usize> {
        let c = self.rep(c);
        let cur = self.get(c, col);
        if cur != -1 {
            return Some(self.rep(cur as usize));
        }
        if self.total_defined >= self.max_cosets {
            return None;
        }
        let new_c = self.parent.len();
        self.table.resize((new_c + 1) * self.num_cols, -1);
        self.parent.push(new_c as u32);
        self.alive.push(true);
        self.set(c, col, new_c as i32);
        self.set(new_c, inv_col(col), c as i32);
        self.total_defined += 1;
        self.live_count += 1;
        if self.live_count > self.max_live {
            self.max_live = self.live_count;
        }
        Some(new_c)
    }

    #[inline]
    fn register_coincidence(&mut self, a: usize, b: usize) {
        let a = self.rep(a);
        let b = self.rep(b);
        if a != b {
            self.coinc_queue.push((a, b));
        }
    }

    fn process_coincidences(&mut self) {
        while let Some((raw_a, raw_b)) = self.coinc_queue.pop() {
            let mut a = self.rep(raw_a);
            let mut b = self.rep(raw_b);
            if a == b {
                continue;
            }
            if a > b {
                std::mem::swap(&mut a, &mut b);
            }
            self.parent[b] = a as u32;
            self.alive[b] = false;
            self.live_count -= 1;
            self.coincidences += 1;
            for col in 0..self.num_cols {
                let v_raw = self.get(b, col);
                if v_raw == -1 {
                    continue;
                }
                let v = self.rep(v_raw as usize);
                let ic = inv_col(col);
                if self.get(v, ic) == b as i32 {
                    self.set(v, ic, -1);
                }
                let ex_raw = self.get(a, col);
                if ex_raw == -1 {
                    self.set(a, col, v as i32);
                    let cur_back = self.get(v, ic);
                    if cur_back == -1 {
                        self.set(v, ic, a as i32);
                    } else {
                        let rb = self.rep(cur_back as usize);
                        if rb != a {
                            self.register_coincidence(rb, a);
                        }
                    }
                } else {
                    let ex = self.rep(ex_raw as usize);
                    if ex != v {
                        self.register_coincidence(ex, v);
                    }
                    let cur_back = self.get(v, ic);
                    if cur_back == -1 {
                        self.set(v, ic, a as i32);
                    } else {
                        let rb = self.rep(cur_back as usize);
                        if rb != a {
                            self.register_coincidence(rb, a);
                        }
                    }
                }
            }
        }
    }

    fn scan_and_fill(&mut self, start: usize, word: &[usize], allow_define: bool) -> bool {
        let s = self.rep(start);
        if !self.alive[s] {
            return true;
        }
        let mut f = s;
        let mut b = s;
        let mut i: isize = 0;
        let mut j: isize = word.len() as isize - 1;
        while i <= j {
            let col = word[i as usize];
            let nxt = self.get(f, col);
            if nxt != -1 {
                f = self.rep(nxt as usize);
                i += 1;
                continue;
            }
            let rcol = inv_col(word[j as usize]);
            let prv = self.get(b, rcol);
            if prv != -1 {
                b = self.rep(prv as usize);
                j -= 1;
                continue;
            }
            if i == j {
                self.set(f, col, b as i32);
                let ic = inv_col(col);
                let cur_back = self.get(b, ic);
                if cur_back == -1 {
                    self.set(b, ic, f as i32);
                } else {
                    let rb = self.rep(cur_back as usize);
                    if rb != f {
                        self.register_coincidence(rb, f);
                        self.process_coincidences();
                    }
                }
                return true;
            }
            if !allow_define {
                return true;
            }
            match self.define(f, col) {
                Some(new_c) => {
                    f = new_c;
                    i += 1;
                }
                None => return false,
            }
        }
        if f != b {
            self.register_coincidence(f, b);
            self.process_coincidences();
        }
        true
    }

    fn pick_next_undefined(&self, w_coset: f64, w_undef: f64) -> Option<(usize, usize)> {
        let mut best_score = f64::NEG_INFINITY;
        let mut best: Option<(usize, usize)> = None;
        for c in 0..self.alive.len() {
            if !self.alive[c] {
                continue;
            }
            let base = c * self.num_cols;
            let mut undef = 0usize;
            for col in 0..self.num_cols {
                if self.table[base + col] == -1 {
                    undef += 1;
                }
            }
            if undef == 0 {
                continue;
            }
            let score = w_coset * (c as f64) + w_undef * (undef as f64);
            if score > best_score {
                for col in 0..self.num_cols {
                    if self.table[base + col] == -1 {
                        best_score = score;
                        best = Some((c, col));
                        break;
                    }
                }
            }
        }
        best
    }

    fn run(
        &mut self,
        group: &str,
        felsch: bool,
        w_coset: f64,
        w_undef: f64,
        max_steps: usize,
    ) -> (bool, Option<usize>, f64, &'static str) {
        let t0 = Instant::now();
        let subgens = self.subgroup_gens.clone();
        for g in &subgens {
            if !self.scan_and_fill(0, g, true) {
                return (false, None, t0.elapsed().as_secs_f64(), "Exceeded max_cosets in subgroup scan");
            }
        }
        let rels = self.relators.clone();
        while self.steps < max_steps {
            self.steps += 1;
            let len = self.alive.len();
            for c in 0..len {
                if !self.alive[c] {
                    continue;
                }
                for r in &rels {
                    if !self.scan_and_fill(c, r, !felsch) {
                        return (
                            false,
                            None,
                            t0.elapsed().as_secs_f64(),
                            if felsch { "Exceeded max_cosets in Felsch scan" } else { "Exceeded max_cosets in HLT scan" },
                        );
                    }
                }
            }
            match self.pick_next_undefined(w_coset, w_undef) {
                None => {
                    let idx = self.live_count;
                    return (true, Some(idx), t0.elapsed().as_secs_f64(), "");
                }
                Some((c, col)) => {
                    if self.define(c, col).is_none() {
                        return (false, None, t0.elapsed().as_secs_f64(), "Exceeded max_cosets during define");
                    }
                }
            }
        }
        let _ = group;
        (false, None, t0.elapsed().as_secs_f64(), "Reached max_steps")
    }

    fn export_lean_cert(&mut self, path: &str, mod_name: &str) -> std::io::Result<()> {
        use std::io::Write;
        // Collect live cosets and reindex to 0..n-1
        let mut live = Vec::new();
        for c in 0..self.alive.len() {
            if self.alive[c] {
                live.push(c);
            }
        }
        let n = live.len();
        let mut map = vec![0usize; self.alive.len()];
        for (idx, &c) in live.iter().enumerate() {
            map[c] = idx;
        }
        let mut f = std::fs::File::create(path)?;
        writeln!(f, "/- Auto-generated Todd-Coxeter coset table certificate for {} (order {}) -/", mod_name, n)?;
        writeln!(f, "namespace Cert_{}", mod_name)?;
        writeln!(f, "")?;
        writeln!(f, "def numCosets : Nat := {}", n)?;
        writeln!(f, "def numCols : Nat := {}", self.num_cols)?;
        writeln!(f, "")?;
        write!(f, "def table : Array (Array Nat) := #[")?;
        for (i, &c) in live.iter().enumerate() {
            if i > 0 { write!(f, ",")?; }
            write!(f, "\n  #[")?;
            for col in 0..self.num_cols {
                if col > 0 { write!(f, ", ")?; }
                let raw = self.get(c, col);
                let tgt = if raw >= 0 { map[self.rep(raw as usize)] } else { 0 };
                write!(f, "{}", tgt)?;
            }
            write!(f, "]")?;
        }
        writeln!(f, "\n]")?;
        writeln!(f, "")?;
        write!(f, "def relators : List (List Nat) := [")?;
        for (ri, r) in self.relators.iter().enumerate() {
            if ri > 0 { write!(f, ", ")?; }
            write!(f, "[")?;
            for (wi, &col) in r.iter().enumerate() {
                if wi > 0 { write!(f, ", ")?; }
                write!(f, "{}", col)?;
            }
            write!(f, "]")?;
        }
        writeln!(f, "]")?;
        writeln!(f, "")?;
        writeln!(f, "def step (c col : Nat) : Nat :=")?;
        writeln!(f, "  (table.getD c #[]).getD col c")?;
        writeln!(f, "")?;
        writeln!(f, "def applyWord (c : Nat) (w : List Nat) : Nat :=")?;
        writeln!(f, "  w.foldl step c")?;
        writeln!(f, "")?;
        writeln!(f, "def checkRowBounds : Bool :=")?;
        writeln!(f, "  table.size == numCosets && table.all (fun row => row.size == numCols && row.all (· < numCosets))")?;
        writeln!(f, "")?;
        writeln!(f, "def checkInverses : Bool :=")?;
        writeln!(f, "  (List.range numCosets).all (fun c =>")?;
        writeln!(f, "    (List.range (numCols / 2)).all (fun g =>")?;
        writeln!(f, "      let a := 2 * g; let b := 2 * g + 1")?;
        writeln!(f, "      step (step c a) b == c && step (step c b) a == c))")?;
        writeln!(f, "")?;
        writeln!(f, "def checkRelators : Bool :=")?;
        writeln!(f, "  (List.range numCosets).all (fun c =>")?;
        writeln!(f, "    relators.all (fun r => applyWord c r == c))")?;
        writeln!(f, "")?;
        writeln!(f, "def isValid : Bool := checkRowBounds && checkInverses && checkRelators")?;
        writeln!(f, "")?;
        writeln!(f, "theorem cert_valid : isValid = true := by native_decide")?;
        writeln!(f, "")?;
        writeln!(f, "end Cert_{}", mod_name)?;
        Ok(())
    }
}

fn get_presentation(name: &str) -> Result<(usize, Vec<Vec<usize>>, Vec<Vec<usize>>), String> {
    let c = comm(&[A], &[B]);
    let ca = comm(&c, &[A]);
    let cb = comm(&c, &[B]);
    match name {
        "C5" => Ok((1, vec![word_pow(&[A], 5)], vec![])),
        "C5xC5" => Ok((2, vec![word_pow(&[A], 5), word_pow(&[B], 5), c], vec![])),
        "Heisenberg_F5" => Ok((
            2,
            vec![word_pow(&[A], 5), word_pow(&[B], 5), ca, cb],
            vec![],
        )),
        "B25_nilp_class3" => {
            let rels = vec![
                word_pow(&[A], 5),
                word_pow(&[B], 5),
                word_pow(&[A, B], 5),
                word_pow(&[A, BI], 5),
                comm(&ca, &[A]),
                comm(&ca, &[B]),
                comm(&cb, &[A]),
                comm(&cb, &[B]),
            ];
            Ok((2, rels, vec![]))
        }
        "B25_nilp_class3_collapse_c" => {
            let rels = vec![
                word_pow(&[A], 5),
                word_pow(&[B], 5),
                word_pow(&[A, B], 5),
                word_pow(&[A, BI], 5),
                c,
            ];
            Ok((2, rels, vec![]))
        }
        "B25_trunc_L1" => {
            let rels = free_reduced_words(1).into_iter().map(|w| word_pow(&w, 5)).collect();
            Ok((2, rels, vec![]))
        }
        "B25_trunc_L2" => {
            let rels = free_reduced_words(2).into_iter().map(|w| word_pow(&w, 5)).collect();
            Ok((2, rels, vec![]))
        }
        _ => Err(format!("Unknown group: {}", name)),
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut group = "Heisenberg_F5".to_string();
    let mut mode = "hlt".to_string();
    let mut max_cosets: usize = 50000;
    let mut max_steps: usize = 50000;
    let mut w_coset: f64 = -1.0;
    let mut w_undef: f64 = 0.0;
    let mut expected_index: usize = 0;
    let mut export_lean: Option<String> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--group" => { group = args[i + 1].clone(); i += 2; }
            "--mode" => { mode = args[i + 1].clone(); i += 2; }
            "--max-cosets" => { max_cosets = args[i + 1].parse().unwrap(); i += 2; }
            "--max-steps" => { max_steps = args[i + 1].parse().unwrap(); i += 2; }
            "--w-coset" => { w_coset = args[i + 1].parse().unwrap(); i += 2; }
            "--w-undef" => { w_undef = args[i + 1].parse().unwrap(); i += 2; }
            "--expected-index" => { expected_index = args[i + 1].parse().unwrap(); i += 2; }
            "--export-lean" => { export_lean = Some(args[i + 1].clone()); i += 2; }
            other => {
                eprintln!("Unknown arg: {}", other);
                std::process::exit(2);
            }
        }
    }

    let (ngens, rels, subgens) = match get_presentation(&group) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{}", e);
            std::process::exit(2);
        }
    };
    let nrels = rels.len();
    let nsub = subgens.len();
    let felsch = mode == "felsch";
    let mut tc = ToddCoxeter::new(ngens, rels, subgens, max_cosets);
    let (conv, idx, elapsed, notes) = tc.run(&group, felsch, w_coset, w_undef, max_steps);
    let idx_str = match idx {
        Some(v) => v.to_string(),
        None => "None".to_string(),
    };
    println!(
        "engine=rust group={} policy={}_wc{}_wu{} converged={} index={} live={} total_def={} max_live={} coinc={} steps={} time={:.6}s relators={} subgens={}",
        group, mode, w_coset, w_undef, conv, idx_str,
        tc.live_count, tc.total_defined, tc.max_live, tc.coincidences,
        tc.steps, elapsed, nrels, nsub
    );
    if !notes.is_empty() {
        println!("notes={}", notes);
    }
    if expected_index > 0 {
        if !conv || idx != Some(expected_index) {
            eprintln!("MISMATCH: expected index={}, got converged={} index={}", expected_index, conv, idx_str);
            std::process::exit(1);
        }
        println!("VERIFIED: index == {}", expected_index);
    }
    if !conv {
        std::process::exit(1);
    }
    if let Some(path) = export_lean {
        if let Err(e) = tc.export_lean_cert(&path, &group) {
            eprintln!("Failed to export Lean cert: {}", e);
            std::process::exit(1);
        }
        println!("exported_lean={}", path);
    }
}
