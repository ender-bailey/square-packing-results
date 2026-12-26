"""Run check43 over a range of cases, one output line per case. It can be stopped and started again.

    python3 -I run.py SQUARES EXE LOG FIRST LAST JOBS      SQUARES is 41 or 42, LAST is not included

Cases that already have a PASS line in LOG are skipped. So a second run with a build that has more angle
bins, on the same LOG, does only the cases that the first one left undecided.
"""
import os
import subprocess
import sys
import threading
from concurrent.futures import ThreadPoolExecutor

# Rounds, root rounds, step limit, search mode, penalty, threshold. They steer the search only and
# cannot turn an open case into a pass.
SETTINGS = ["5", "11", "200000", "3733", "65", "6000"]


def main():
    squares, exe, log = int(sys.argv[1]), os.path.abspath(sys.argv[2]), sys.argv[3]
    first, last, jobs = map(int, sys.argv[4:7])
    if squares not in (41, 42):
        raise SystemExit("SQUARES must be 41 or 42")
    env = {**os.environ, "VAC": str(45 - squares)}
    done = set()
    if os.path.exists(log):
        with open(log) as f:
            done = {int(line.split()[1]) for line in f if line.endswith("\n") and line.startswith("PASS ")}
    todo = [i for i in range(first, last) if i not in done]
    lock = threading.Lock()

    def one(i):
        r = subprocess.run([exe, str(i), *SETTINGS], capture_output=True, text=True, env=env)
        line = r.stdout.strip()
        ok = r.returncode == 0 and line.startswith(f"PASS {i} ")
        if not ok:
            line = f"OPEN {i} exit={r.returncode} {line} {r.stderr.strip()}"
        with lock, open(log, "a") as f:
            f.write(line + "\n")
        return ok

    with ThreadPoolExecutor(jobs) as pool:
        closed = sum(pool.map(one, todo))
    print(f"{closed} of {len(todo)} cases closed, {len(done)} skipped")
    return 0 if closed == len(todo) else 1


if __name__ == "__main__":
    sys.exit(main())
