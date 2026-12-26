"""Decide exactly whether unit squares fit in a square without overlapping.

Two convex polygons have disjoint interiors exactly when some edge direction of
one of them separates them. For two squares that leaves four directions to try.
All arithmetic is on ``Fraction``; there is no tolerance anywhere.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations

from .certificate import Certificate, Square

Vector = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class Report:
    n: int
    side: Fraction
    pairs: int
    failures: list[str] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return not self.failures


def edge_directions(square: Square) -> tuple[Vector, Vector]:
    """Exact unit vectors along the two edge directions."""
    t = square.t
    scale = 1 + t * t
    cos, sin = (1 - t * t) / scale, 2 * t / scale
    return (cos, sin), (-sin, cos)


def corners(square: Square) -> list[Vector]:
    (ux, uy), (vx, vy) = edge_directions(square)
    return [
        (square.x + (a * ux + b * vx) / 2, square.y + (a * uy + b * vy) / 2)
        for a, b in ((-1, -1), (1, -1), (1, 1), (-1, 1))
    ]


def _shadow(points: list[Vector], axis: Vector) -> tuple[Fraction, Fraction]:
    values = [x * axis[0] + y * axis[1] for x, y in points]
    return min(values), max(values)


def separated(a: Square, b: Square) -> bool:
    """True when the interiors are disjoint. Touching counts as separated."""
    dx, dy = b.x - a.x, b.y - a.y
    if dx * dx + dy * dy >= 2:
        return True  # each square lies in a disc of radius sqrt(2)/2
    pa, pb = corners(a), corners(b)
    for axis in (*edge_directions(a), *edge_directions(b)):
        a_low, a_high = _shadow(pa, axis)
        b_low, b_high = _shadow(pb, axis)
        if a_high <= b_low or b_high <= a_low:
            return True
    return False


def check(certificate: Certificate) -> Report:
    side, squares = certificate.side, certificate.squares
    failures = []
    if len(squares) != certificate.n:
        failures.append(f"{len(squares)} squares given, but n = {certificate.n}")
    for i, square in enumerate(squares):
        if not all(0 <= x <= side and 0 <= y <= side for x, y in corners(square)):
            failures.append(f"square {i} leaves the container")
    pairs = 0
    for (i, a), (j, b) in combinations(enumerate(squares), 2):
        pairs += 1
        if not separated(a, b):
            failures.append(f"squares {i} and {j} overlap")
    return Report(certificate.n, side, pairs, failures)


def round_up(value: Fraction, places: int = 15) -> str:
    """Decimal string that is never below ``value``."""
    scale = 10**places
    scaled = -(-value.numerator * scale // value.denominator)
    sign, scaled = ("-", -scaled) if scaled < 0 else ("", scaled)
    return f"{sign}{scaled // scale}.{scaled % scale:0{places}d}"
