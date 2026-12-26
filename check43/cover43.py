#!/usr/bin/env python3
"""Exact check that every unit square in a square of side 7 contains one of 45 marks.

Adapted from s30_598_dec21/original/cover.py by Joost de Winter (MIT, see ../LICENSE.de-Winter)
at commit 8ae6f7c of https://github.com/JoostdeWinter/square-packing. Changed: the marks and
the side. Integer arithmetic only. Tilts run over tan(theta/2) in [0, 5/12], which contains
[0, 45 degrees]; reflections of the marks give the rest. The tilt 0 follows by continuity,
because the squares are closed.
"""

# Coordinates relative to the centre, in thousandths. Rows alternate 6 and 7 marks.
HEIGHTS = [902, 1768, 2634, 3500, 4366, 5232, 6098]
MARKS = [
    (x, y - 3500)
    for r, y in enumerate(HEIGHTS)
    for x in (range(-2500, 2501, 1000) if r % 2 == 0 else range(-3000, 3001, 1000))
]


def linear(a, x, b, y):
    """a*x + b*y on homogeneous coefficient vectors of equal degree."""
    if len(x) != len(y):
        raise ValueError("degree mismatch")
    return tuple(a*i + b*j for i, j in zip(x, y))


def product(x, y):
    """Multiply two homogeneous quadratics."""
    a, b, c = x
    e, f, g = y
    return (a*e, a*f + b*e, a*g + b*f + c*e, b*g + c*f, c*g)


def ge(x, y):
    """Coefficient dominance suffices for x >= y on the whole interval."""
    if len(x) != len(y):
        raise ValueError("degree mismatch")
    return all(a >= b for a, b in zip(x, y))


def fixed(edge, choose):
    """Suggest a constant sweep line. Its validity is checked independently."""
    v = choose(edge[0], edge[1] // 2, edge[2])
    return (v, 2*v, v)


def checked(a, b, m):
    # t in [a/m,b/m]. The variables of the homogeneous forms are (1-z,z).
    c = (m*m - a*a, 2*(m*m - a*b), m*m - b*b)
    s = (2*m*a, 2*m*(a+b), 2*m*b)
    d = (m*m + a*a, 2*(m*m + a*b), m*m + b*b)
    w = linear(1, c, 1, s)
    A = linear(3500, d, -500, w)
    C = product(A, d)
    B = product(A, w)
    negB = tuple(-x for x in B)

    # Rectangle [left,right] x [low,high] of centres for each mark.
    left, right, low, high = [], [], [], []
    for x, y in MARKS:
        X = linear(x, c, y, s)
        Y = linear(-x, s, y, c)
        left.append(linear(1, X, -500, d))
        right.append(linear(1, X, 500, d))
        low.append(linear(1, Y, -500, d))
        high.append(linear(1, Y, 500, d))
    ids = range(len(MARKS))

    # Order is a heuristic. Every forward step is verified.
    if a == 0:
        lines = left + right
    else:
        lines = [fixed(x, max) for x in left] + [fixed(x, min) for x in right]
    lines.sort(key=sum)
    if not ge(negB, product(lines[0], d)) or not ge(product(lines[-1], d), B):
        return False

    # Edges of the overlap graph for the vertical intervals.
    meet = [{j for j in ids if ge(high[i], low[j]) and ge(high[j], low[i])}
            for i in ids]
    bottom = {i for i in ids if ge(negB, product(low[i], d))}
    top = {i for i in ids if ge(product(high[i], d), B)}
    clo = [product(c, y) for y in low]
    slo = [product(s, y) for y in low]
    chi = [product(c, y) for y in high]
    shi = [product(s, y) for y in high]

    for L, R in zip(lines, lines[1:]):
        if ge(L, R) or ge(product(L, d), B) or ge(negB, product(R, d)):
            continue  # no interior point needs this step
        active = {i for i in ids if ge(L, left[i]) and ge(right[i], R)}
        # Wall bounds for L <= X <= R. For t > 0, s and c are positive.
        # s*Y >= p, c*Y >= q, s*Y <= r, c*Y <= u.
        p = linear(1, product(c, L), -1, C)
        q = linear(-1, product(s, R), -1, C)
        r = linear(1, product(c, R), 1, C)
        u = linear(-1, product(s, L), 1, C)
        seen = {i for i in active if i in bottom or ge(p, slo[i]) or ge(q, clo[i])}
        todo = set(seen)
        while todo:
            i = todo.pop()
            if i in top or ge(shi[i], r) or ge(chi[i], u):
                break  # a connected chain spans every admissible Y
            extra = (active & meet[i]) - seen
            todo.update(extra)
            seen.update(extra)
        else:
            return False
    return True


def sweep(a, b, m, depth=0):
    if checked(a, b, m):
        return 1, depth
    if depth >= 15:
        raise RuntimeError(f"unverified interval [{a}/{m}, {b}/{m}]")
    n1, k1 = sweep(2*a, a+b, 2*m, depth+1)
    n2, k2 = sweep(a+b, 2*b, 2*m, depth+1)
    return n1+n2, max(k1, k2)


if __name__ == "__main__":
    assert len(MARKS) == 45
    pieces, depth = sweep(0, 5, 12)
    print(f"COVER PASS {pieces} tilt intervals, depth {depth}")
