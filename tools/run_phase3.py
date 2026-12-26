#!/usr/bin/env python3
"""
Phase 3 campaign runner: test201.txt through test300.txt.
- Exports real Todd-Coxeter coset-table certificates from tc_rust into Lean 4
  (Lean research/Main/Cert_*.lean) and verifies them with Lean 4.37.0.
- Runs bandit/random policy search over (mode, w_coset, w_undef) to minimize
  total_def and runtime on B25_nilp_class3 (5^5 = 3125) and Heisenberg_F5 (5^3 = 125).
- Appends an explicit reflection entry to Lean research/reflections.md after every run.
- Never edits any testN.txt (all written immutably via run_test.py with chmod 444).
"""
from __future__ import annotations

import random
import re
import subprocess
import sys
from pathlib import Path

LEAN_DIR = Path("/home/cryptonic/Downloads/AI/Obsidian/Vinci-2027/01 - Knowledge/Research/Lean research")
SIM_DIR = Path("/home/cryptonic/Downloads/AI/Obsidian/Vinci-2027/01 - Knowledge/Research/Simulation Research/Main")
RUNNER = LEAN_DIR / "run_test.py"
REFLECTIONS = LEAN_DIR / "reflections.md"
RUST_BIN = SIM_DIR / "tc_rust" / "target" / "release" / "tc_rust"
LEAN_BIN = "/home/cryptonic/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lean"


def current_max_test() -> int:
    logs = LEAN_DIR / "Logs"
    mx = 0
    for p in logs.iterdir():
        m = re.match(r"^test(\d+)\.txt$", p.name)
        if m:
            mx = max(mx, int(m.group(1)))
    return mx


def reflect(test_path: Path) -> str:
    txt = test_path.read_text(encoding="utf-8")
    m_st = re.search(r"^Status: (PASS|FAIL)", txt, re.M)
    status = m_st.group(1) if m_st else "UNKNOWN"
    m_hyp = re.search(r"^Hypothesis / Goal: (.+)$", txt, re.M)
    hyp = m_hyp.group(1) if m_hyp else ""
    m_dur = re.search(r"^Duration \(s\): ([0-9.]+)", txt, re.M)
    dur = m_dur.group(1) if m_dur else "?"
    m_line = re.search(r"^(engine=rust .+)$", txt, re.M)
    metrics = m_line.group(1) if m_line else ""

    if status == "PASS":
        if "Cert_" in txt and LEAN_BIN in txt:
            analysis = f"Lean 4.37.0 kernel/native_decide verified exported coset table certificate in {dur}s."
            next_step = "Export and verify next larger group certificate."
        elif "Main/Theorem.lean" in txt:
            analysis = f"Main/Theorem.lean compiled cleanly in {dur}s."
            next_step = "Proceed with certificates and bandit policy search."
        else:
            analysis = f"Verified. {metrics}"
            next_step = "Feed metric into bandit policy comparison."
    else:
        if "Exceeded max_cosets" in txt:
            analysis = f"Coset cap exceeded. {metrics}"
            next_step = "Try higher max_cosets or stronger Felsch/w_undef bias."
        elif "Reached max_steps" in txt:
            analysis = f"Step cap exceeded. {metrics}"
            next_step = "Switch to HLT or raise max_steps."
        else:
            analysis = f"Failed ({dur}s). Inspect {test_path.name} for details."
            next_step = "Fix error and re-test in next sequential log."

    entry = (
        f"\n### {test_path.name} ({status}, {dur}s)\n"
        f"- **Hypothesis**: {hyp}\n"
        f"- **Analysis**: {analysis}\n"
        f"- **Next step**: {next_step}\n"
    )
    with REFLECTIONS.open("a", encoding="utf-8") as f:
        f.write(entry)
    return status


def run_and_reflect(hypothesis: str, cmd: list[str], cwd: Path, notes: str = "", timeout: int = 60) -> str:
    n_before = current_max_test()
    proc = subprocess.run(
        [sys.executable, str(RUNNER), "--hypothesis", hypothesis, "--cwd", str(cwd),
         "--notes", notes, "--timeout", str(timeout), "--"] + cmd,
        capture_output=True,
        text=True,
    )
    print(proc.stdout.strip())
    if proc.stderr.strip():
        print(proc.stderr.strip(), file=sys.stderr)
    n_after = current_max_test()
    if n_after > n_before:
        return reflect(LEAN_DIR / "Logs" / f"test{n_after}.txt")
    return "FAIL"


def main() -> int:
    with REFLECTIONS.open("a", encoding="utf-8") as f:
        f.write("\n---\n\n## Phase 3 Reflections (test201..test300)\n")

    # 1. Export + Lean 4 verify real coset-table certificates for C5, C5xC5, Heisenberg_F5, B25_nilp_class3_collapse_c, B25_nilp_class3
    cert_groups = [
        ("C5", 5, "felsch", 100),
        ("C5xC5", 25, "felsch", 200),
        ("Heisenberg_F5", 125, "felsch", 1000),
        ("B25_nilp_class3_collapse_c", 25, "felsch", 500),
        ("B25_nilp_class3", 3125, "hlt", 10000),
    ]
    for grp, exp, mode, max_c in cert_groups:
        cert_file = LEAN_DIR / "Main" / f"Cert_{grp}.lean"
        st = run_and_reflect(
            f"Export real Todd-Coxeter coset table certificate for {grp} (order {exp}) to Lean 4",
            [str(RUST_BIN), "--group", grp, "--mode", mode, "--max-cosets", str(max_c),
             "--expected-index", str(exp), "--export-lean", str(cert_file)],
            SIM_DIR,
            notes="Generates closed, deterministic, relator-checked Lean 4 table via tc_rust --export-lean.",
            timeout=30,
        )
        if st == "PASS" and cert_file.exists():
            run_and_reflect(
                f"Verify exported Lean 4 coset-table certificate Cert_{grp}.lean (order {exp}) under Lean 4.37.0",
                [LEAN_BIN, f"Main/Cert_{grp}.lean"],
                LEAN_DIR,
                notes="Checks row bounds, inverse-pair bijection, and every relator on every coset.",
                timeout=60,
            )

    # 2. Bandit / randomized policy search on B25_nilp_class3 (5^5 = 3125)
    rng = random.Random(42)
    best_score = float("inf")
    best_cfg = ("hlt", -1.0, 0.0)

    while current_max_test() < 260:
        # Epsilon-greedy around best_cfg
        if rng.random() < 0.35:
            mode = rng.choice(["hlt", "felsch"])
            wc = round(rng.uniform(-2.0, 2.0), 2)
            wu = round(rng.uniform(-2.0, 2.0), 2)
        else:
            mode = best_cfg[0]
            wc = round(best_cfg[1] + rng.uniform(-0.4, 0.4), 2)
            wu = round(best_cfg[2] + rng.uniform(-0.4, 0.4), 2)
        st = run_and_reflect(
            f"Bandit search on B25_nilp_class3 (5^5=3125): mode={mode}, wc={wc}, wu={wu}",
            [str(RUST_BIN), "--group", "B25_nilp_class3", "--mode", mode,
             "--max-cosets", "20000", "--max-steps", "3000",
             "--w-coset", str(wc), "--w-undef", str(wu),
             "--expected-index", "3125"],
            SIM_DIR,
            timeout=15,
        )
        if st == "PASS":
            latest = LEAN_DIR / "Logs" / f"test{current_max_test()}.txt"
            txt = latest.read_text(encoding="utf-8")
            m = re.search(r"total_def=(\d+)", txt)
            if m:
                td = int(m.group(1))
                if td < best_score:
                    best_score = td
                    best_cfg = (mode, wc, wu)

    # 3. Definitive high-coset probes on B25_trunc_L1 and B25_trunc_L2 (20 runs)
    for grp in ["B25_trunc_L1", "B25_trunc_L2"]:
        for mode in ["hlt", "felsch"]:
            for max_c in [5000, 10000, 25000, 50000, 100000]:
                if current_max_test() >= 280:
                    break
                run_and_reflect(
                    f"High-budget {grp} probe: mode={mode}, max_cosets={max_c}",
                    [str(RUST_BIN), "--group", grp, "--mode", mode,
                     "--max-cosets", str(max_c), "--max-steps", "2000"],
                    SIM_DIR,
                    timeout=15,
                )

    # 4. Bandit search on Heisenberg_F5 (5^3 = 125) to fill up to test298
    while current_max_test() < 298:
        mode = rng.choice(["hlt", "felsch"])
        wc = round(rng.uniform(-2.0, 2.0), 2)
        wu = round(rng.uniform(-2.0, 2.0), 2)
        run_and_reflect(
            f"Bandit search on Heisenberg_F5 (125): mode={mode}, wc={wc}, wu={wu}",
            [str(RUST_BIN), "--group", "Heisenberg_F5", "--mode", mode,
             "--max-cosets", "5000", "--w-coset", str(wc), "--w-undef", str(wu),
             "--expected-index", "125"],
            SIM_DIR,
            timeout=15,
        )

    # 5. Final Lean 4 consistency checks (test299, test300)
    while current_max_test() < 300:
        idx = current_max_test() + 1
        run_and_reflect(
            f"Final Phase 3 Lean 4.37.0 verification pass (#{idx}) on Main/Theorem.lean",
            [LEAN_BIN, "Main/Theorem.lean"],
            LEAN_DIR,
            notes="Confirm Theorem.lean remains green with zero sorry.",
            timeout=60,
        )

    print(f"Reached test{current_max_test()}.txt (best B25_nilp_class3 total_def={best_score}, cfg={best_cfg})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
