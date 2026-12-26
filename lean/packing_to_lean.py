"""Write a packing certificate as a Lean theorem that the kernel checks (PackingCheck.lean).

    PYTHONPATH=src python3 lean/packing_to_lean.py n072/n072.cert.json lean/N072.lean

The output needs no trust in this script: the Lean theorem names the number of squares and the side.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from math import lcm
from pathlib import Path

from verify import load, round_up

HEAD = """import PackingCheck

/-! Made by `lean/packing_to_lean.py` from `{source}`. Do not edit. -/

namespace Packings.N{n:03d}

open Theory

/-- The squares, with centres in units of `1 / d`, where `d` is the first number below. -/
def squares : List RatSquare := [
{rows}]

theorem passes : check
    {d}
    {side} squares = true := by
  decide +kernel

/-- {n} unit squares fit in a square of side {shown}. -/
theorem packs : Sq26.Packs {n} ({top} / {bottom}) :=
  packs_of_check passes rfl (by norm_num)

#print axioms packs

end Packings.N{n:03d}
"""


def to_lean(source: str, digits: int = 12) -> str:
    certificate = load(source)
    numbers = [certificate.side, *(v for q in certificate.squares for v in (q.x, q.y))]
    d = lcm(*(v.denominator for v in numbers))
    rows = [
        f"  ⟨{q.x * d}, {q.y * d}, {q.t.numerator}, {q.t.denominator}⟩"
        for q in certificate.squares
    ]
    shown = round_up(certificate.side, digits)
    bound = Fraction(shown)
    return HEAD.format(
        source=source,
        n=certificate.n,
        rows=",\n".join(rows),
        d=d,
        side=certificate.side * d,
        shown=shown,
        top=bound.numerator,
        bottom=bound.denominator,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("certificate")
    parser.add_argument("output")
    args = parser.parse_args()
    Path(args.output).write_text(to_lean(args.certificate), encoding="utf-8")


if __name__ == "__main__":
    main()
