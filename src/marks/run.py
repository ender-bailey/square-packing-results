"""check-marks SIDE: show that 43 (or 42) unit squares do not fit below SIDE, at most 7."""
import argparse
import csv
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import numpy as np

from .cover import cover
from .search import classes, first_polygons, refute, rows43

BASE = {}


def ready(side, unused):
    marks = rows43(side)
    BASE.update(side=side, polygons=first_polygons(marks, side), cases=classes(marks, side, unused))


def one(job):
    i, nodes = job
    begin = time.process_time()
    case = BASE["cases"][i]
    ok, info = refute(BASE["polygons"], case, 7, BASE["side"], nodes)
    return i, name(i), "closed" if ok else "open", int(info[0]), int(info[1]), \
        round(time.process_time() - begin, 1)


def name(i):
    return " ".join(map(str, BASE["cases"][i]))


def save(path, side, rows):
    with open(path + ".new", "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["case", "unused", "result", "nodes", "depth", "cpu_s", "side"])
        w.writerows((*r, side) for r in sorted(rows))
    Path(path + ".new").replace(path)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("side", type=float)
    ap.add_argument("--squares", type=int, default=43, choices=(42, 43))
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--nodes", type=int, default=20_000, help="limit per case")
    ap.add_argument("--cases", help="for example 0,5,17 (default: all)")
    ap.add_argument("--out", help="CSV file, one row per case; an existing one is continued")
    args = ap.parse_args(argv)
    if not 6 < args.side <= 7:
        ap.error("SIDE must be above 6 and at most 7")
    marks = np.array(rows43(7.0))
    boxes, gap = cover(marks, np.unique(marks[:, 1]))
    print(f"every unit square in side 7 contains a mark: {gap is None} ({boxes} boxes)", flush=True)
    if gap is not None:
        return 1
    unused = len(marks) - args.squares                    # every square owns one mark
    ready(args.side, unused)
    count = len(BASE["cases"])
    todo = [int(c) for c in args.cases.split(",")] if args.cases else range(count)
    begin, rows = time.time(), []
    if args.out and Path(args.out).exists():              # go on where an earlier run stopped
        with open(args.out, newline="") as f:
            for r in csv.DictReader(f):
                i = int(r["case"])
                if float(r["side"]) != args.side or r["unused"] != name(i):
                    ap.error(f"{args.out} is from another run")
                if r["result"] == "closed":
                    rows.append((i, r["unused"], "closed", int(r["nodes"]), int(r["depth"]),
                                 float(r["cpu_s"])))
        print(f"{len(rows)} cases taken from {args.out}", flush=True)
    done = {r[0] for r in rows}
    with ProcessPoolExecutor(args.jobs, initializer=ready, initargs=(args.side, unused)) as pool:
        for job in as_completed([pool.submit(one, (i, args.nodes)) for i in todo if i not in done]):
            rows.append(job.result())
            print(*rows[-1], flush=True)
            if args.out:
                save(args.out, args.side, rows)
    shut = sum(r[2] == "closed" for r in rows)
    print(f"{shut} of {len(rows)} cases closed at side {args.side}, {count} cases in all, "
          f"{sum(r[-1] for r in rows):.0f} CPU s, {time.time() - begin:.0f} s")
    return 0 if shut == count else 1
