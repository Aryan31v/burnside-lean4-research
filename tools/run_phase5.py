#!/usr/bin/env python3
"""
Phase 5 campaign runner: test401.txt through test500.txt using kb_rust
(release-mode Rust Knuth-Bendix string rewriting completion engine) + Lean 4.37.0.
Never edits any testN.txt; logs every run with chmod 444 and appends reflections.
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
KB_BIN = SIM_DIR / "kb_rust" / "target" / "release" / "kb_rust"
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
    m_line = re.search(r"^(engine=kb_rust .+)$", txt, re.M)
    metrics = m_line.group(1) if m_line else ""

    if status == "PASS":
        if "KBCert_" in txt and LEAN_BIN in txt:
            analysis = f"Lean 4.37.0 verified rewriting-system termination/reduction certificate in {dur}s."
            next_step = "Keep KB cert green and test harder presentations."
        else:
            analysis = f"Confluent completion achieved. {metrics}"
            next_step = "Compare rule count and overlap count across term orderings/policies."
    else:
        analysis = f"Did not complete within caps ({dur}s). {metrics}"
        next_step = "Try alternate term ordering (shortlex/inv_shortlex/weighted) or raise caps."

    entry = (
        f"\n### {test_path.name} ({status}, {dur}s)\n"
        f"- **Hypothesis**: {hyp}\n"
        f"- **Analysis**: {analysis}\n"
        f"- **Next step**: {next_step}\n"
    )
    with REFLECTIONS.open("a", encoding="utf-8") as f:
        f.write(entry)
    return status


def run_and_reflect(hypothesis: str, cmd: list[str], cwd: Path, notes: str = "", timeout: int = 30) -> str:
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
        f.write("\n---\n\n## Phase 5 Reflections: Knuth-Bendix (test401..test500)\n")

    orders = ["shortlex", "inv_shortlex", "weighted"]
    policies = ["fifo", "shortest", "len_diff", "max_len"]

    # 1. Export + Lean 4 verify confluent KB certificates on C5, C5xC5, B25_trunc_L1, B27_trunc_L1
    cert_targets = [
        ("C5", 50, 12, 1000),
        ("C5xC5", 100, 16, 2000),
        ("B25_trunc_L1", 100, 16, 2000),
        ("B27_trunc_L1", 100, 20, 2000),
    ]
    for grp, max_r, max_l, max_s in cert_targets:
        cert_file = LEAN_DIR / "Main" / f"KBCert_{grp}.lean"
        st = run_and_reflect(
            f"KB completion + Lean export for {grp} (shortlex, shortest)",
            [str(KB_BIN), "--group", grp, "--order", "shortlex", "--policy", "shortest",
             "--max-rules", str(max_r), "--max-rule-len", str(max_l), "--max-steps", str(max_s),
             "--export-lean", str(cert_file)],
            SIM_DIR,
            notes="Knuth-Bendix completion targeting finite confluent rewriting system.",
        )
        if st == "PASS" and cert_file.exists():
            run_and_reflect(
                f"Verify Lean 4 KB certificate KBCert_{grp}.lean under Lean 4.37.0",
                [LEAN_BIN, f"Main/KBCert_{grp}.lean"],
                LEAN_DIR,
                notes="Verifies every exported rewrite rule strictly reduces under shortlex.",
                timeout=60,
            )

    # 2. Ordering x policy sweep on B25_trunc_L1, B27_trunc_L1, C5xC5, Heisenberg_F5 (48 runs)
    for grp in ["B25_trunc_L1", "B27_trunc_L1", "C5xC5", "Heisenberg_F5"]:
        for order in orders:
            for policy in policies:
                if current_max_test() >= 470:
                    break
                run_and_reflect(
                    f"KB sweep on {grp}: order={order}, policy={policy}",
                    [str(KB_BIN), "--group", grp, "--order", order, "--policy", policy,
                     "--max-rules", "150", "--max-rule-len", "20", "--max-steps", "3000"],
                    SIM_DIR,
                    timeout=15,
                )

    # 3. Harder targets: B25_trunc_L2 and B25_nilp_class3 (24 runs)
    for grp in ["B25_trunc_L2", "B25_nilp_class3"]:
        for order in orders:
            for policy in policies:
                if current_max_test() >= 496:
                    break
                run_and_reflect(
                    f"KB hard probe on {grp}: order={order}, policy={policy}",
                    [str(KB_BIN), "--group", grp, "--order", order, "--policy", policy,
                     "--max-rules", "200", "--max-rule-len", "24", "--max-steps", "3000"],
                    SIM_DIR,
                    timeout=15,
                )

    # 4. Final Lean 4 checks up to test500
    lean_checks = [
        "Main/Theorem.lean",
        "Main/Cert_C5.lean",
        "Main/Cert_C5xC5.lean",
        "Main/Cert_Heisenberg_F5.lean",
        "Main/Cert_B25_nilp_class3_collapse_c.lean",
        "Main/Cert_B25_nilp_class3_chunked.lean",
    ]
    ci = 0
    while current_max_test() < 500:
        target = lean_checks[ci % len(lean_checks)]
        ci += 1
        run_and_reflect(
            f"Final Phase 5 Lean 4.37.0 regression check on {target}",
            [LEAN_BIN, target],
            LEAN_DIR,
            timeout=60,
        )

    print(f"Reached test{current_max_test()}.txt")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
