#!/usr/bin/env python3
"""
Immutable sequential test runner for Lean research/Logs/testN.txt.

Strictly enforces:
- Never overwrites, edits, or deletes any existing testN.txt (uses O_CREAT | O_EXCL).
- Writes exact stdout, stderr, exit code, duration, hypothesis, and command from real execution.
- Marks every finished testN.txt read-only (chmod 0o444).
"""
import argparse
import datetime
import os
import re
import stat
import subprocess
import sys
import time
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
LOGS_DIR = BASE_DIR / "Logs"
TEST_RE = re.compile(r"^test(\d+)\.txt$")


def next_test_number() -> int:
    LOGS_DIR.mkdir(parents=True, exist_ok=True)
    max_n = 0
    for p in LOGS_DIR.iterdir():
        m = TEST_RE.match(p.name)
        if m:
            n = int(m.group(1))
            if n > max_n:
                max_n = n
    return max_n + 1


def write_immutable_log(path: Path, content: str) -> None:
    if path.exists():
        raise FileExistsError(f"Refusing to overwrite existing log: {path}")
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL
    fd = os.open(str(path), flags, 0o644)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(content)
    except Exception:
        raise
    os.chmod(path, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)  # 0o444


def run_once(hypothesis: str, cmd: list[str], cwd: Path, notes: str = "", timeout: int = 120) -> tuple[Path, bool]:
    n = next_test_number()
    log_path = LOGS_DIR / f"test{n}.txt"
    ts = datetime.datetime.now(datetime.timezone.utc).isoformat()
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        rc = proc.returncode
        stdout = proc.stdout
        stderr = proc.stderr
        timed_out = False
    except subprocess.TimeoutExpired as e:
        rc = -1
        stdout = (e.stdout or "") if isinstance(e.stdout, str) else (e.stdout.decode("utf-8", errors="replace") if e.stdout else "")
        stderr = (e.stderr or "") if isinstance(e.stderr, str) else (e.stderr.decode("utf-8", errors="replace") if e.stderr else "")
        stderr += f"\n[TIMEOUT after {timeout}s]"
        timed_out = True
    duration = time.monotonic() - t0
    status = "PASS" if (rc == 0 and not timed_out) else "FAIL"

    content = "\n".join([
        f"=== TEST {n} ===",
        f"Timestamp (UTC): {ts}",
        f"Status: {status}",
        f"Exit Code: {rc}",
        f"Duration (s): {duration:.4f}",
        f"CWD: {cwd}",
        f"Command: {' '.join(cmd)}",
        f"Hypothesis / Goal: {hypothesis}",
        "",
        "--- STDOUT ---",
        stdout.rstrip("\n") if stdout else "<empty>",
        "",
        "--- STDERR ---",
        stderr.rstrip("\n") if stderr else "<empty>",
        "",
        "--- NOTES ---",
        notes if notes else "See status and output above.",
        "",
    ])
    write_immutable_log(log_path, content)
    return log_path, (status == "PASS")


def main() -> int:
    parser = argparse.ArgumentParser(description="Run a single immutable testN.txt experiment.")
    parser.add_argument("--hypothesis", required=True, help="What theorem or hypothesis is tested.")
    parser.add_argument("--cwd", default=str(BASE_DIR), help="Working directory for the command.")
    parser.add_argument("--notes", default="", help="Optional notes for the log.")
    parser.add_argument("--timeout", type=int, default=120, help="Command timeout in seconds.")
    parser.add_argument("cmd", nargs=argparse.REMAINDER, help="Command to execute after --")
    args = parser.parse_args()

    cmd = args.cmd
    if cmd and cmd[0] == "--":
        cmd = cmd[1:]
    if not cmd:
        print("Error: no command specified after --", file=sys.stderr)
        return 2

    log_path, passed = run_once(args.hypothesis, cmd, Path(args.cwd), args.notes, args.timeout)
    print(f"{log_path.name}: {'PASS' if passed else 'FAIL'} ({log_path})")
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
