#!/usr/bin/env python3
"""Check that the search never throws away a real packing.

    python3 controls43.py PATH/TO/jlevy-squares [--side 6950000] [--bins 64]

Takes the best-known packings of 37 to 41 squares that fit in the side from a checkout of jlevy/squares, places
each one at random in the container, and gives check43 the marks its squares own. Every true
centre must survive the reductions, and the search must not close.
"""
import argparse
import math
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
HEIGHTS = [0.902, 1.768, 2.634, 3.5, 4.366, 5.232, 6.098]


def place(text, n, box, seed, bins=64):
    """Lines "mark angle-bin x y" for a random placement of a known packing."""
    side = float(re.search(r"side: '([\d.]+)'", text).group(1))
    number = r"'([-\d.e]+)'"
    pattern = rf"center:\s*- {number}\s*- {number}\s*angle: {number}"
    squares = [tuple(map(float, m)) for m in re.findall(pattern, text)]
    assert len(squares) == n
    shift = (7 - box) / 2
    marks = [
        ((0.5 + i if r % 2 else 1.0 + i) - shift, y - shift)
        for r, y in enumerate(HEIGHTS)
        for i in range(6 + r % 2)
    ]
    rng = random.Random(seed)
    flip_x, flip_y, swap = (rng.random() < 0.5 for _ in range(3))
    grow = rng.uniform(1.0, box / side)
    slack = box - side * grow
    ox, oy = rng.uniform(0, slack), rng.uniform(0, slack)
    used, lines = set(), []
    for x, y, angle in squares:
        x, y = x * grow + ox, y * grow + oy
        if swap:
            x, y, angle = y, x, 90 - angle
        if flip_x:
            x, angle = box - x, -angle
        if flip_y:
            y, angle = box - y, -angle
        a = math.radians(angle % 90)
        c, s = math.cos(a), math.sin(a)
        far = [
            max(abs(c * (p - x) + s * (q - y)), abs(c * (q - y) - s * (p - x)))
            for p, q in marks
        ]
        m = min(range(len(marks)), key=far.__getitem__)
        assert far[m] <= 0.5 + 1e-9 and m not in used
        used.add(m)
        angle_bin = min(bins - 1, int(math.tan(a / 2) * bins))
        lines.append(f"{m} {angle_bin} {round(x * 1e6)} {round(y * 1e6)}")
    return "\n".join(lines) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("squares", type=Path)
    ap.add_argument("--side", type=int, default=6950000)
    ap.add_argument("--bins", type=int, default=64, choices=(64, 128))
    ap.add_argument("--placements", type=int, default=6)
    args = ap.parse_args()
    bad = total = 0
    with tempfile.TemporaryDirectory() as tmp:
        exe, witness = f"{tmp}/check43", f"{tmp}/witness"
        flags = ["-O3", "-march=native", "-std=c++17", f"-DSIDE={args.side}", f"-DBINS={args.bins}"]
        subprocess.run(["g++", *flags, str(HERE / "check43.cc"), "-o", exe], check=True)
        for n in range(37, 42):
            name = f"packing/witnesses/known-best/n-{n:03d}.yaml"
            text = (args.squares / name).read_text()
            if float(re.search(r"side: '([\d.]+)'", text).group(1)) >= args.side / 1e6:
                print(f"n = {n} does not fit, skipped")
                continue
            for seed in range(args.placements):
                Path(witness).write_text(place(text, n, args.side / 1e6, seed, args.bins))
                done = subprocess.run(
                    [exe, "0", "5", "11", "15", "3733", "65", "6000"],
                    env={**os.environ, "WIT": witness},
                    capture_output=True,
                    text=True,
                )
                total += 1
                if done.returncode or "CONTROL OK" not in done.stdout:
                    bad += 1
                    print("FAIL", n, seed, done.stdout, done.stderr)
    print(f"{total - bad} of {total} controls OK")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
