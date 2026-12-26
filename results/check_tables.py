"""Check that the tables hold every case exactly once for both programs.

    python3 -I check_tables.py

The list of cases is made here from the reflections of the 45 marks, without either program. The programs
number the cases differently, so cases are matched by their unused marks. This does not run the search.
"""
import csv
import itertools
import sys
from pathlib import Path

HERE = Path(__file__).parent
ROWS = [(r, i) for r in range(7) for i in range(6 + r % 2)]    # 6, 7, 6, 7, 6, 7, 6 marks
NUMBER = {mark: k for k, mark in enumerate(ROWS)}
FLIP_X = [NUMBER[r, 5 + r % 2 - i] for r, i in ROWS]
FLIP_Y = [NUMBER[6 - r, i] for r, i in ROWS]


def least(marks):
    """The first of the four reflected copies: the name of a case."""
    x = [FLIP_X[k] for k in marks]
    copies = (marks, x, [FLIP_Y[k] for k in marks], [FLIP_Y[k] for k in x])
    return min(tuple(sorted(c)) for c in copies)


def rows(name):
    with open(HERE / name, newline="") as f:
        return list(csv.DictReader(f))


def check(label, unused, table, number, result=None):
    cases = {least(s) for s in itertools.combinations(range(45), unused)}
    names = {least(tuple(map(int, r["unused"].split()))) for r in table}
    good = names == cases and len(table) == len(cases)
    good &= {int(r[number]) for r in table} == set(range(len(cases)))
    good &= result is None or all(r["result"] == result for r in table)
    print(f"{label}: {len(table)} rows for {len(cases)} cases:", "complete" if good else "NOT COMPLETE")
    return good


if __name__ == "__main__":
    both = rows("n041-side-6.90.csv")
    good = check("n = 41, first program", 4, both, "check43_case")
    good &= check("n = 41, second program", 4, both, "marks_case")
    new = rows("n042-side-6.95.csv")
    good &= check("n = 42 at 6.95, first program", 3, new, "look42_case")
    good &= check("n = 42 at 6.95, second program", 3, new, "marks_case")
    good &= check("n = 42 at 6.94, first program", 3, rows("n042-side-6.94-first.csv"), "class", "PASS")
    good &= check("n = 42 at 6.94, second program", 3, rows("n042-side-6.94-second.csv"), "case", "closed")
    sys.exit(0 if good else 1)
