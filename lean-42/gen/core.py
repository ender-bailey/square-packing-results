"""Angle bins for the check that every unit square has a mark near its centre.

The test of Li's `cpCheck` in floating point, with bins halved where it fails."""
import numpy as np


def bin_ok(L, rho, M, ta, tb, eps=1e-12):
    cs = lambda t: ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))
    c0, s0 = cs(ta)
    c1, s1 = cs(tb)
    cm, sm = cs((ta + tb) / 2)
    d = max(s1 * cm - c1 * sm, c0 * sm - s0 * cm)
    r, h = rho / (1 + d), (c1 + s0) / 2
    P = np.c_[M[:, 0] * cm + M[:, 1] * sm, -M[:, 0] * sm + M[:, 1] * cm]
    P = P[np.argsort(P[:, 1], kind='stable')]
    X = np.sort(np.r_[P[:, 0] - r, P[:, 0] + r])
    if X[0] > h * (cm + sm) or X[-1] < (L - h) * (cm + sm):
        return False
    for a, b in zip(X, X[1:]):
        lo = max((a * cm - (L - h)) / sm, (h - b * sm) / cm, h * cm - (L - h) * sm)
        hi = min((b * cm - h) / sm, (L - h - a * sm) / cm, (L - h) * cm - h * sm)
        if hi < lo - eps:
            continue
        q = lo
        for x, y in P:
            if x - r <= a and b <= x + r and y - r <= q:
                q = max(q, y + r)
        if not (q > lo + eps and hi + eps <= q):
            return False
    return True


def core_bins(board, den=2 ** 20, limit=20000):
    """Numerators over den, from 0 to den. Raises an error where the marks leave a gap."""
    L, rho = float(board.side), float(board.rho)
    M = np.array([[float(x), float(y)] for x, y in board.marks])
    out, n = [0], 0
    todo = [(den * k // 64, den * (k + 1) // 64) for k in range(64)][::-1]
    while todo:
        a, b = todo.pop()
        n += 1
        if bin_ok(L, rho, M, a / den, b / den):
            out.append(b)
        elif b - a < 16 or n > limit:
            raise SystemExit(f'some unit square near tan(angle / 2) = {a / den} seems to have no mark near its centre')
        else:
            todo += [((a + b) // 2, b), (a, (a + b) // 2)]
    return out
