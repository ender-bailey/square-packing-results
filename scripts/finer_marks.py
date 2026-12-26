"""Run cases of the marks method with finer angle bins.

    uv run python scripts/finer_marks.py 6.9 --unused "9 19 25 35"
    uv run python scripts/finer_marks.py 6.9 --log cases.txt --out second.csv --jobs 4
    uv run python scripts/finer_marks.py 6.9 --squares 41 --cases 0-9999 --bins 96 --out a.csv --jobs 4

A case that ``check-marks`` or ``check43`` leaves undecided may only need more than 64 angle bins.
This runs the second program (src/marks) with ``--bins`` of them, on a copy with that one constant
changed, because the compiled code has the number built in. The argument in src/marks/PROOF.md holds
for any number of bins.

``--log`` takes the output of ``check43`` and runs its INCOMPLETE cases, keeping its case numbers.
Those differ from the numbers of ``check-marks``, so compare cases by their unused marks. ``--cases``
takes a range in the numbering of ``check-marks``, both ends included, and goes on where the CSV file
stopped. For n = 41 at side 6.9, 96 bins took the least time of 64, 96 and 128.

``--tries 40`` tries out up to 40 halvings of a tile and takes the best. This saves time on hard cases.
"""
import argparse
import csv
import shutil
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from functools import lru_cache
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1] / "src" / "marks"


def finer(bins, folder):
    """Write a copy of the package with another number of bins, and put it first on the path."""
    shutil.copytree(SOURCE, folder / "marks", ignore=shutil.ignore_patterns("__pycache__"))
    code = folder / "marks" / "search.py"
    text = code.read_text()
    if text.count("\nB = 64 ") != 1:
        raise SystemExit("src/marks/search.py no longer sets B = 64")
    code.write_text(text.replace("\nB = 64 ", f"\nB = {bins} "))
    use(str(folder))


def use(folder):
    sys.path.insert(0, folder)


@lru_cache(1)
def base(side):
    from marks.search import first_polygons, rows43
    return first_polygons(rows43(side), side)


def one(job):
    case, unused, side, nodes, tries = job
    from marks.search import OPTS, refute
    polygons = base(side)
    begin = time.process_time()
    ok, info = refute(polygons, unused, 7, side, nodes, (*OPTS[:3], tries, OPTS[4]))
    return [case, " ".join(map(str, unused)), "closed" if ok else "open", int(info[0]), int(info[1]),
            round(time.process_time() - begin, 1), side]


def undecided(log):
    """(case, unused marks) of each case in the log with no PASS, from the mask of marks in use."""
    passed, rest = set(), {}
    for line in log.read_text().splitlines():
        f = line.split()
        if f and f[0] == "PASS":
            passed.add(int(f[1]))
        elif "INCOMPLETE" in f:
            k = f.index("INCOMPLETE")
            mask = int(f[k + 2], 16)
            rest[int(f[k + 1])] = tuple(i for i in range(45) if not mask >> i & 1)
        elif f:
            raise SystemExit(f"cannot read: {line}")
    return [(i, u) for i, u in sorted(rest.items()) if i not in passed]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("side", type=float)
    ap.add_argument("--unused", action="append", default=[], help='for example "9 19 25 35"')
    ap.add_argument("--log", type=Path, help="output of check43")
    ap.add_argument("--squares", type=int, choices=(41, 42, 43), help="with --cases")
    ap.add_argument("--cases", help="for example 0-9999, numbered as in check-marks")
    ap.add_argument("--bins", type=int, default=128)
    ap.add_argument("--nodes", type=int, default=20_000)
    ap.add_argument("--tries", type=int, default=0, help="halvings to try out before each choice")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--out", type=Path, help="CSV file to add to; cases closed there are skipped")
    a = ap.parse_args()
    if not 6 < a.side <= 7:
        ap.error("SIDE must be above 6 and at most 7")
    todo = [("", tuple(map(int, u.split()))) for u in a.unused] + (undecided(a.log) if a.log else [])
    if a.bins < 64 or a.bins % 2:                       # 45 degrees has to be the end of a bin
        ap.error("--bins must be even and at least 64")
    if bool(a.squares) != bool(a.cases):
        ap.error("--squares and --cases go together")
    head, done = "case,unused,result,nodes,depth,cpu_s,side,bins", set()
    if a.out and a.out.exists():
        with open(a.out, newline="") as f:
            done = {r["unused"] for r in csv.DictReader(f)
                    if r["result"] == "closed" and float(r["side"]) == a.side}
    elif a.out:
        a.out.write_text(head + "\n")
    shut = 0
    with tempfile.TemporaryDirectory() as tmp:
        finer(a.bins, Path(tmp))
        if a.cases:
            from marks.search import classes, rows43
            first, last = map(int, a.cases.split("-"))
            listed = classes(rows43(a.side), a.side, 45 - a.squares)
            if not 0 <= first <= last < len(listed):
                ap.error(f"there are {len(listed)} cases, numbered from 0")
            todo += [(i, listed[i]) for i in range(first, last + 1)]
        jobs = [(c, u, a.side, a.nodes, a.tries) for c, u in todo if " ".join(map(str, u)) not in done]
        with ProcessPoolExecutor(a.jobs, initializer=use, initargs=(tmp,)) as pool:
            for job in as_completed([pool.submit(one, j) for j in jobs]):
                row = [*job.result(), a.bins]
                shut += row[2] == "closed"
                print(*row, flush=True)
                if a.out:
                    with open(a.out, "a", newline="") as f:
                        csv.writer(f, lineterminator="\n").writerow(row)
    print(f"{shut} of {len(jobs)} cases closed at side {a.side} with {a.bins} bins")
    return 0 if shut == len(jobs) else 1


if __name__ == "__main__":
    sys.exit(main())
