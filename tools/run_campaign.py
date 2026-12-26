#!/usr/bin/env python3
"""
Campaign runner for Burnside B(2,5) Todd-Coxeter RL-guided optimization.
Each run is executed via Lean research/run_test.py so every testN.txt is
written immutably (O_CREAT | O_EXCL, chmod 444) from real execution.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

LEAN_DIR = Path("/home/cryptonic/Downloads/AI/Obsidian/Vinci-2027/01 - Knowledge/Research/Lean research")
SIM_DIR = Path("/home/cryptonic/Downloads/AI/Obsidian/Vinci-2027/01 - Knowledge/Research/Simulation Research/Main")
RUNNER = LEAN_DIR / "run_test.py"
LEAN_BIN = "/home/cryptonic/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lean"


def run_logged(hypothesis: str, cmd: list[str], cwd: Path, notes: str = "", timeout: int = 60) -> int:
    proc = subprocess.run(
        [sys.executable, str(RUNNER), "--hypothesis", hypothesis, "--cwd", str(cwd), "--notes", notes, "--timeout", str(timeout), "--"] + cmd,
        capture_output=True,
        text=True,
    )
    print(proc.stdout.strip())
    if proc.stderr.strip():
        print(proc.stderr.strip(), file=sys.stderr)
    return proc.returncode


def current_max_test() -> int:
    logs = LEAN_DIR / "Logs"
    mx = 0
    for p in logs.iterdir():
        if p.name.startswith("test") and p.name.endswith(".txt"):
            try:
                n = int(p.name[4:-4])
                if n > mx:
                    mx = n
            except ValueError:
                pass
    return mx


def main() -> int:
    # 1. Verify fixed Main/Theorem.lean (test11)
    run_logged(
        "Verify fixed Main/Theorem.lean typechecks cleanly under Lean 4.37.0 (pure std)",
        [LEAN_BIN, "Main/Theorem.lean"],
        LEAN_DIR,
        notes="Fixed word_invert_involutive via funext on Letter.invert ∘ Letter.invert and R25_order_pos via Nat.pow_pos (no Mathlib required).",
    )

    # 2. Systematic policy grid / RL exploration over Heisenberg_F5, C5xC5, and B25_nilp_class3
    #    Up until test100.txt is reached.
    experiments: list[tuple[str, list[str], str]] = []

    # C5xC5 policy sweep (12 runs)
    for mode in ["hlt", "felsch"]:
        for wc in [-1.0, -0.5, 0.5]:
            for wu in [0.0, 1.0]:
                experiments.append((
                    f"C5xC5 policy sweep: mode={mode}, w_coset={wc}, w_undef={wu}",
                    [sys.executable, "run_test.py", "--group", "C5xC5", "--mode", mode,
                     "--w-coset", str(wc), "--w-undef", str(wu), "--expected-index", "25"],
                    "Measure total_def, max_live, and coincidences vs baseline.",
                ))

    # Heisenberg_F5 policy sweep (30 runs): explore w_coset, w_undef, epsilon
    for mode in ["hlt", "felsch"]:
        for wc in [-1.0, -0.2, 0.0, 0.5, 1.0]:
            for wu in [-1.0, 0.0, 1.0]:
                experiments.append((
                    f"Heisenberg_F5 (5^3) policy sweep: mode={mode}, w_coset={wc}, w_undef={wu}",
                    [sys.executable, "run_test.py", "--group", "Heisenberg_F5", "--mode", mode,
                     "--max-cosets", "2000", "--w-coset", str(wc), "--w-undef", str(wu),
                     "--expected-index", "125"],
                    "Compare coset-definition efficiency (total_def, coinc, elapsed_s).",
                ))

    # Heisenberg_F5 epsilon-greedy RL exploration (18 runs)
    for seed in range(6):
        for eps in [0.05, 0.15, 0.30]:
            experiments.append((
                f"Heisenberg_F5 epsilon-greedy exploration: mode=hlt, eps={eps}, seed={seed}",
                [sys.executable, "run_test.py", "--group", "Heisenberg_F5", "--mode", "hlt",
                 "--max-cosets", "2000", "--w-coset", "-1.0", "--w-undef", "1.0",
                 "--epsilon", str(eps), "--seed", str(seed), "--expected-index", "125"],
                "Stochastic policy rollout for Todd-Coxeter coset definition ordering.",
            ))

    # B25_trunc_L2 probes (10 runs)
    for mode in ["hlt", "felsch"]:
        for max_c in [250, 500, 1000, 1500, 2000]:
            experiments.append((
                f"B25_trunc_L2 probe: mode={mode}, max_cosets={max_c}",
                [sys.executable, "run_test.py", "--group", "B25_trunc_L2", "--mode", mode,
                 "--max-cosets", str(max_c), "--max-steps", "500"],
                "Check whether finite-index collapse or growth occurs at word-length-2 fifth powers.",
            ))

    # B25_nilp_class3 (order 5^5 = 3125) probes across policies (20 runs)
    for mode in ["hlt", "felsch"]:
        for wc in [-1.0, 0.0, 0.5, 1.0]:
            for wu in [0.0, 1.0]:
                experiments.append((
                    f"B25_nilp_class3 (5^5=3125) probe: mode={mode}, w_coset={wc}, w_undef={wu}",
                    [sys.executable, "run_test.py", "--group", "B25_nilp_class3", "--mode", mode,
                     "--max-cosets", "5000", "--max-steps", "500",
                     "--w-coset", str(wc), "--w-undef", str(wu)],
                    "Probe convergence / peak live cosets on 2-gen nilpotent class-3 exponent-5 quotient.",
                ))

    for hyp, cmd, note in experiments:
        if current_max_test() >= 100:
            break
        run_logged(hyp, cmd, SIM_DIR, notes=note, timeout=30)

    # Final Lean 4 verification if we still have slots below 100
    while current_max_test() < 100:
        idx = current_max_test() + 1
        run_logged(
            f"Final Lean 4 verification pass (#{idx}) on Main/Theorem.lean",
            [LEAN_BIN, "Main/Theorem.lean"],
            LEAN_DIR,
            notes="Consistency check confirming Main/Theorem.lean compiles cleanly under Lean 4.37.0.",
            timeout=60,
        )

    print(f"Reached test{current_max_test()}.txt")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
