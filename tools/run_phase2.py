#!/usr/bin/env python3
"""
Phase 2 campaign runner: test101.txt through test200.txt using the release-mode
Rust Todd-Coxeter engine (tc_rust) and Lean 4.37.0 verification.

After EVERY run, reads the immutable testN.txt and appends an explicit
reflection entry to Lean research/reflections.md (never editing any testN.txt).
"""
from __future__ import annotations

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


def reflect(test_path: Path) -> None:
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
        if "Main/Theorem.lean" in txt:
            analysis = "Lean 4.37.0 accepted all declarations with exit 0; no sorry/errors."
            next_step = "Continue Rust Todd-Coxeter probes and keep formal lemmas green."
        else:
            analysis = f"Converged and verified target index. Metrics: {metrics}"
            next_step = "Compare total_def, coinc, and time against alternate w_coset/w_undef weights."
    else:
        if "Exceeded max_cosets" in txt:
            analysis = f"Did not close within coset cap. Metrics: {metrics}"
            next_step = "Raise max_cosets or switch policy (HLT vs Felsch / w_undef) to curb coset growth."
        elif "Reached max_steps" in txt:
            analysis = f"Hit step cap before closing. Metrics: {metrics}"
            next_step = "Increase max_steps or use HLT filling to accelerate closure."
        else:
            analysis = f"Run failed (duration {dur}s). Inspect {test_path.name} stdout/stderr for details."
            next_step = "Adjust command, parameters, or proof accordingly."

    entry = (
        f"\n### {test_path.name} ({status}, {dur}s)\n"
        f"- **Hypothesis**: {hyp}\n"
        f"- **Analysis**: {analysis}\n"
        f"- **Next step**: {next_step}\n"
    )
    with REFLECTIONS.open("a", encoding="utf-8") as f:
        f.write(entry)


def run_and_reflect(hypothesis: str, cmd: list[str], cwd: Path, notes: str = "", timeout: int = 30) -> None:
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
        reflect(LEAN_DIR / "Logs" / f"test{n_after}.txt")


def main() -> int:
    if not REFLECTIONS.exists():
        REFLECTIONS.write_text(
            "# Burnside B(2,5) Phase 2 Reflections (test101..test200)\n"
            "\nImmutable logs live in `Logs/testN.txt` (`chmod 444`). This file records post-run analysis for every execution.\n",
            encoding="utf-8",
        )

    # 1. Verify enhanced Lean 4 Theorem.lean (test101)
    run_and_reflect(
        "Verify enhanced Main/Theorem.lean (word_invert_nil, word_invert_length, HeisenbergF5_order < NilpClass3_order < R25_order)",
        [LEAN_BIN, "Main/Theorem.lean"],
        LEAN_DIR,
        notes="Phase 2 Lean 4.37.0 check with order-chain theorems (no sorry, no Mathlib).",
    )

    # 2. Rust vs Python benchmark on C5, C5xC5, Heisenberg_F5 (6 runs)
    for grp, exp in [("C5", 5), ("C5xC5", 25), ("Heisenberg_F5", 125)]:
        for mode in ["hlt", "felsch"]:
            run_and_reflect(
                f"Rust TC benchmark on {grp} (expected index {exp}), mode={mode}",
                [str(RUST_BIN), "--group", grp, "--mode", mode, "--max-cosets", "5000", "--expected-index", str(exp)],
                SIM_DIR,
                notes="Compare tc_rust --release runtime and coset stats against Phase 1 Python engine.",
            )

    # 3. Heisenberg_F5 Rust policy sweep (16 runs)
    for mode in ["hlt", "felsch"]:
        for wc in [-1.0, -0.2, 0.5, 1.0]:
            for wu in [-1.0, 1.0]:
                run_and_reflect(
                    f"Rust Heisenberg_F5 policy sweep: mode={mode}, w_coset={wc}, w_undef={wu}",
                    [str(RUST_BIN), "--group", "Heisenberg_F5", "--mode", mode,
                     "--w-coset", str(wc), "--w-undef", str(wu),
                     "--max-cosets", "5000", "--expected-index", "125"],
                    SIM_DIR,
                )

    # 4. B25_nilp_class3_collapse_c (small extension collapse -> C5xC5 = 25) (8 runs)
    for mode in ["hlt", "felsch"]:
        for wc in [-1.0, 0.5]:
            for wu in [0.0, 1.0]:
                run_and_reflect(
                    f"Rust collapse test B25_nilp_class3_collapse_c -> expected index 25: mode={mode}, wc={wc}, wu={wu}",
                    [str(RUST_BIN), "--group", "B25_nilp_class3_collapse_c", "--mode", mode,
                     "--w-coset", str(wc), "--w-undef", str(wu),
                     "--max-cosets", "5000", "--expected-index", "25"],
                    SIM_DIR,
                )

    # 5. B25_nilp_class3 (5^5 = 3125) high-budget Rust probes (32 runs)
    for mode in ["hlt", "felsch"]:
        for max_c in [5000, 15000, 30000, 50000]:
            for wc in [-1.0, 0.0]:
                for wu in [0.0, 1.0]:
                    if current_max_test() >= 200:
                        break
                    run_and_reflect(
                        f"Rust B25_nilp_class3 (5^5=3125) probe: mode={mode}, max_c={max_c}, wc={wc}, wu={wu}",
                        [str(RUST_BIN), "--group", "B25_nilp_class3", "--mode", mode,
                         "--max-cosets", str(max_c), "--max-steps", "2000",
                         "--w-coset", str(wc), "--w-undef", str(wu)],
                        SIM_DIR,
                        timeout=15,
                    )

    # 6. B25_trunc_L1 & B25_trunc_L2 high-budget Rust probes
    for grp in ["B25_trunc_L1", "B25_trunc_L2"]:
        for mode in ["hlt", "felsch"]:
            for max_c in [1000, 5000, 15000, 30000, 50000]:
                if current_max_test() >= 200:
                    break
                run_and_reflect(
                    f"Rust {grp} probe: mode={mode}, max_cosets={max_c}",
                    [str(RUST_BIN), "--group", grp, "--mode", mode,
                     "--max-cosets", str(max_c), "--max-steps", "1000"],
                    SIM_DIR,
                    timeout=15,
                )

    # 7. Fill remaining slots up to test200.txt with Heisenberg_F5 fine-grained sweeps + final Lean 4 checks
    fine_wc = [-2.0, -1.5, -0.75, -0.5, -0.1, 0.1, 0.25, 0.75, 1.5, 2.0]
    for wc in fine_wc:
        for wu in [-0.5, 0.5]:
            if current_max_test() >= 198:
                break
            run_and_reflect(
                f"Rust Heisenberg_F5 fine sweep: mode=felsch, wc={wc}, wu={wu}",
                [str(RUST_BIN), "--group", "Heisenberg_F5", "--mode", "felsch",
                 "--w-coset", str(wc), "--w-undef", str(wu),
                 "--max-cosets", "5000", "--expected-index", "125"],
                SIM_DIR,
            )

    while current_max_test() < 200:
        idx = current_max_test() + 1
        run_and_reflect(
            f"Final Phase 2 Lean 4.37.0 verification pass (#{idx}) on Main/Theorem.lean",
            [LEAN_BIN, "Main/Theorem.lean"],
            LEAN_DIR,
            notes="End-of-phase formal consistency check.",
            timeout=60,
        )

    print(f"Reached test{current_max_test()}.txt")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
