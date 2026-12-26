"""Refute packings of unit squares by marks, unused marks and lines (see PROOF.md).

Floating point with a safety margin: every rule is weakened by EPS = 1e-8, far more than
the rounding error that a polygon can collect. Polygons only ever lose points that a
weakened rule excludes.
"""
import math

import numpy as np
from numba import njit

B = 64                       # angle bins in a quarter turn
R = 4 * B                    # grid directions
MAXV = 40                    # corners per polygon; an update that needs more is skipped
EPS = 1e-8
DEEP = 160                   # depth of the search tree, the last layer being kept for trials
OPTS = 1.9, 2.45, .02, 0, 1.0  # see refute

W = math.pi / 2 / B
C = math.cos(W / 2)          # a grid pair around a direction: weights add to at most 1/C
DIRS = np.array([(math.cos(W * g), math.sin(W * g)) for g in range(R)])


def _spread(a):              # half width of a unit square, seen at angle a from its side
    return (abs(math.cos(a)) + abs(math.sin(a))) / 2


# Least half width of a tile of bin k in grid direction g (concave between grid angles).
HALF = np.array([[min(_spread(W * (g - k)), _spread(W * (g - k - 1))) for g in range(R)]
                 for k in range(B)])
WALL = HALF[:, 0].copy()


def _depth(a):               # lines this close to the centre cut a chord of length >= 1
    c, s = math.cos(a), math.sin(a)
    return (c + s) / 2 - c * s


# (c + s)/2 - cs falls to its least value at 45 degrees, so bin ends suffice.
DEPTH = np.array([min(_depth(W * k), _depth(W * (k + 1))) for k in range(B)])


@njit(cache=True)
def hull(q, n, out):
    """Convex hull of q[:n], anticlockwise. Returns its size, or -1 if out is too small."""
    for i in range(1, n):                                 # insertion sort
        x, y = q[i, 0], q[i, 1]
        j = i - 1
        while j >= 0 and (q[j, 0] > x or (q[j, 0] == x and q[j, 1] > y)):
            q[j + 1, 0], q[j + 1, 1] = q[j, 0], q[j, 1]
            j -= 1
        q[j + 1, 0], q[j + 1, 1] = x, y
    m = 0
    for i in range(n):
        if m == 0 or q[i, 0] != q[m - 1, 0] or q[i, 1] != q[m - 1, 1]:
            q[m, 0], q[m, 1] = q[i, 0], q[i, 1]
            m += 1
    if 2 * m > len(out):
        return -1
    if m < 3:
        for i in range(m):
            out[i, 0], out[i, 1] = q[i, 0], q[i, 1]
        return m
    k = 0
    for pas in range(2):
        low = k + 1 if pas == 0 else k
        for r in range(m):
            i = r if pas == 0 else m - 1 - r
            if pas == 1 and r == 0:
                continue
            while k > low and ((out[k - 1, 0] - out[k - 2, 0]) * (q[i, 1] - out[k - 1, 1])
                               <= (out[k - 1, 1] - out[k - 2, 1]) * (q[i, 0] - out[k - 1, 0])):
                k -= 1
            out[k, 0], out[k, 1] = q[i, 0], q[i, 1]
            k += 1
    return k - 1 if k - 1 <= MAXV else -1


@njit(cache=True)
def clip(p, n, a, b, c, tmp, out):
    """Part of p[:n] with a x + b y <= c. -2: unchanged, -1: no room, else the size."""
    worst = -1e300
    for i in range(n):
        worst = max(worst, a * p[i, 0] + b * p[i, 1] - c)
    if worst <= 0:
        return -2
    m = 0
    for i in range(n):
        j = i + 1 if i + 1 < n else 0
        u = a * p[i, 0] + b * p[i, 1] - c
        v = a * p[j, 0] + b * p[j, 1] - c
        if u <= 0:
            tmp[m, 0], tmp[m, 1] = p[i, 0], p[i, 1]
            m += 1
        if (u < 0 < v) or (v < 0 < u):
            r = u / (u - v)
            tmp[m, 0] = p[i, 0] + r * (p[j, 0] - p[i, 0])
            tmp[m, 1] = p[i, 1] + r * (p[j, 1] - p[i, 1])
            m += 1
    return hull(tmp, m, out)


@njit(cache=True)
def carve(p, n, f, m, first, tmp, out):
    """Hull of p[:n] without the open region where a x + b y < c for all rows of f[:m].

    ``first`` is the row to try first. Returns as ``clip`` does.
    """
    inside = np.zeros(MAXV, np.bool_)
    count, last = 0, first
    for i in range(n):
        x, y = p[i, 0], p[i, 1]
        if f[last, 0] * x + f[last, 1] * y >= f[last, 2]:
            continue
        ok = True
        for h in range(1, m // 2 + 2):                    # look outwards from there
            for g in (last + h, last - h):
                g %= m
                if f[g, 0] * x + f[g, 1] * y >= f[g, 2]:
                    ok, last = False, g
                    break
            if not ok:
                break
        if ok:
            inside[i] = True
            count += 1
    if count == 0:
        return -2
    if count == n:
        return 0
    k = 0
    for i in range(n):
        j = i + 1 if i + 1 < n else 0
        if not inside[i]:
            tmp[k, 0], tmp[k, 1] = p[i, 0], p[i, 1]
            k += 1
        if inside[i] != inside[j]:
            s, e = (i, j) if inside[i] else (j, i)
            t = 1.0                                       # first exit from s towards e
            for g in range(m):
                u = f[g, 0] * p[s, 0] + f[g, 1] * p[s, 1] - f[g, 2]
                v = f[g, 0] * p[e, 0] + f[g, 1] * p[e, 1] - f[g, 2]
                if v >= 0 and u < 0:
                    t = min(t, u / (u - v))
            tmp[k, 0] = p[s, 0] + t * (p[e, 0] - p[s, 0])
            tmp[k, 1] = p[s, 1] + t * (p[e, 1] - p[s, 1])
            k += 1
    return hull(tmp, k, out)


# A tile is a slot: corners V[slot, bin], sizes N[slot, bin], boxes Q[slot, bin] as
# (x0, x1, y0, y1), and Z[slot] = the box over all bins, then for each axis the interval of
# lines that cut a chord >= 1 whatever the pose. N = 0 marks an impossible bin.
@njit(cache=True)
def refresh(V, N, Q, Z, s):
    z = Z[s]
    z[0], z[1], z[2], z[3] = 1e9, -1e9, 1e9, -1e9
    z[4], z[5], z[6], z[7] = -1e9, 1e9, -1e9, 1e9
    alive = False
    for k in range(B):
        n = N[s, k]
        if n == 0:
            continue
        alive = True
        q = Q[s, k]
        q[0], q[1], q[2], q[3] = 1e9, -1e9, 1e9, -1e9
        for i in range(n):
            x, y = V[s, k, i, 0], V[s, k, i, 1]
            q[0], q[1], q[2], q[3] = min(q[0], x), max(q[1], x), min(q[2], y), max(q[3], y)
        for o in (0, 2):
            z[o], z[o + 1] = min(z[o], q[o]), max(z[o + 1], q[o + 1])
            z[4 + o] = max(z[4 + o], q[o + 1] - DEPTH[k] + EPS)
            z[5 + o] = min(z[5 + o], q[o] + DEPTH[k] - EPS)
    return alive


@njit(cache=True)
def own(at, V, N, Q, Z, d, i):
    """The slot of tile i at depth d, copied from the parent if it is not d's own."""
    n = at.shape[1]
    s, t = at[d, i], d * n + i
    if s != t:
        for k in range(B):
            N[t, k] = N[s, k]
            for a in range(N[s, k]):
                V[t, k, a, 0], V[t, k, a, 1] = V[s, k, a, 0], V[s, k, a, 1]
            for a in range(4):
                Q[t, k, a] = Q[s, k, a]
        Z[t] = Z[s]
        at[d, i] = t
    return t


@njit(cache=True)
def put(V, N, s, k, out, n):
    N[s, k] = n
    for a in range(n):
        V[s, k, a, 0], V[s, k, a, 1] = out[a, 0], out[a, 1]


@njit(cache=True)
def crop(at, V, N, Q, Z, d, i, axis, lo, hi, tmp, out):
    """Keep poses of tile i whose coordinate c has c <= lo - DEPTH or c >= hi + DEPTH.

    Use lo = -inf or hi = inf to ask for one side. Returns (changed, alive).
    """
    changed, s = False, at[d, i]
    a, b = (1.0, 0.0) if axis == 0 else (0.0, 1.0)
    for k in range(B):
        if N[s, k] == 0:
            continue
        u, v = lo - DEPTH[k] + EPS, hi + DEPTH[k] - EPS
        x0, x1 = Q[s, k, 2 * axis], Q[s, k, 2 * axis + 1]
        if x0 > u and x1 < v:
            n = 0
        elif x0 > u and x0 < v:
            n = clip(V[s, k], N[s, k], -a, -b, -v, tmp, out)
        elif x1 < v and x1 > u:
            n = clip(V[s, k], N[s, k], a, b, u, tmp, out)
        else:
            continue
        if n >= 0:
            s = own(at, V, N, Q, Z, d, i)
            put(V, N, s, k, out, n)
            changed = True
    return changed, refresh(V, N, Q, Z, s) if changed else True


@njit(cache=True)
def central(at, V, N, Q, Z, d, i, axis, v, tmp, out):
    """Keep poses of tile i that cut a chord >= 1 from the line at v."""
    s = own(at, V, N, Q, Z, d, i)
    a, b = (1.0, 0.0) if axis == 0 else (0.0, 1.0)
    for k in range(B):
        for sign in (1.0, -1.0):
            if N[s, k]:
                n = clip(V[s, k], N[s, k], sign * a, sign * b,
                         sign * v + DEPTH[k] - 3 * EPS, tmp, out)
                if n >= 0:
                    put(V, N, s, k, out, n)
    return refresh(V, N, Q, Z, s)


@njit(cache=True)
def lines(at, Z, V, N, Q, d, most, todo, tmp, out):
    """At most ``most`` tiles can cut a long chord from one line. True: contradiction."""
    n = at.shape[1]
    for axis in (0, 1):
        for i in range(n):                                # sweep over left ends
            lo = Z[at[d, i], 4 + 2 * axis]
            if lo > Z[at[d, i], 5 + 2 * axis]:
                continue
            count, hi = 0, 1e9
            for j in range(n):
                z = Z[at[d, j]]
                if z[4 + 2 * axis] <= lo <= z[5 + 2 * axis]:
                    count += 1
                    hi = min(hi, z[5 + 2 * axis])
            if count > most:
                return True
            if count < most:
                continue
            for j in range(n):                            # the others stay off lines lo..hi
                z = Z[at[d, j]]
                if z[4 + 2 * axis] <= lo and z[5 + 2 * axis] >= hi:
                    continue
                if z[2 * axis + 1] <= lo - .5 or z[2 * axis] >= hi + .5:
                    continue
                changed, alive = crop(at, V, N, Q, Z, d, j, axis, lo, hi, tmp, out)
                if not alive:
                    return True
                if changed:
                    todo[j] = max(todo[j], .1)
    return False


@njit(cache=True, fastmath=True)
def least(p, n, m):
    """m[g] = least DIRS[g].p over the corners p[:n]."""
    for g in range(R):
        m[g] = DIRS[g, 0] * p[0, 0] + DIRS[g, 1] * p[0, 1]
    for a in range(1, n):
        x, y = p[a, 0], p[a, 1]
        for g in range(R):
            v = DIRS[g, 0] * x + DIRS[g, 1] * y
            m[g] = v if v < m[g] else m[g]


@njit(cache=True)
def limits(V, N, s, low, any_, src):
    """Per grid direction g: low[u, g] = least g.p over bin u of the source tile s.

    any_[g]: over all bins, plus the source's half width (target normal rules).
    src[g]: over the two bins that have g as an end (source normal rules).
    """
    any_[:] = 1e300
    src[:] = 1e300
    for u in range(B):
        if N[s, u] == 0:
            continue
        m = low[u]
        least(V[s, u], N[s, u], m)
        for g in range(R):
            any_[g] = min(any_[g], m[g] + HALF[u, g])
        for j in range(4):
            for e in (0, 1):
                g = (u + e + j * B) % R
                src[g] = min(src[g], m[g] + C / 2)


@njit(cache=True)
def planes(N, s, k, low, any_, src, f):
    """Rows (a, b, c): a target tile of bin k needs a x + b y >= c for at least one."""
    m = 0
    for g in range(R):
        c = src[g] + HALF[k, g]
        r = g % B
        if r == k or r == (k + 1) % B:                    # g is an end of a target normal bin
            # for r == k: bins k; for the far end: also bin k, a quarter turn along
            c = min(c, any_[g] + C / 2)
            if N[s, k]:
                c = min(c, low[k, g] + C)
        if c < 1e200:
            f[m, 0], f[m, 1], f[m, 2] = DIRS[g, 0], DIRS[g, 1], c - 4 * EPS
            m += 1
    return m


@njit(cache=True)
def squeeze(at, V, N, Q, Z, d, most, todo, steps, small, work):
    """Apply the pair and line rules until little changes. True: contradiction.

    todo[i] is how much tile i has shrunk since it was last used as a source.
    """
    tmp, out, low, any_, src, f = work
    n = at.shape[1]
    if lines(at, Z, V, N, Q, d, most, todo, tmp, out):
        return True
    ready = np.zeros(B, np.int64)
    store = np.zeros((B, R, 3))
    for step in range(steps):
        j = 0
        for i in range(n):
            if todo[i] > todo[j]:
                j = i
        if todo[j] < small:
            break
        todo[j] = 0
        s = at[d, j]
        limits(V, N, s, low, any_, src)
        ready[:] = -1
        zs = Z[s]
        mx, my = (zs[0] + zs[1]) / 2, (zs[2] + zs[3]) / 2
        for i in range(n):
            if i == j:
                continue
            t = at[d, i]
            z = Z[t]
            if (z[0] >= zs[1] + 1.4143 or z[1] <= zs[0] - 1.4143
                    or z[2] >= zs[3] + 1.4143 or z[3] <= zs[2] - 1.4143):
                continue
            score, bins, changed = 0.0, 0, False
            for k in range(B):
                if N[t, k] == 0:
                    continue
                bins += 1
                if ready[k] < 0:
                    ready[k] = planes(N, s, k, low, any_, src, store[k])
                m = ready[k]
                q = Q[t, k]
                if m == R:                                # no corner can be excluded?
                    g = store[k]
                    if (q[0] >= g[0, 2] or q[2] >= g[B, 2] or -q[1] >= g[2 * B, 2]
                            or -q[3] >= g[3 * B, 2]):
                        continue
                ang = math.atan2((q[2] + q[3]) / 2 - my, (q[0] + q[1]) / 2 - mx) / W
                first = min(m - 1, int((ang % R) * m / R))
                e = carve(V[t, k], N[t, k], store[k], m, first, tmp, out)
                if e < 0:
                    continue
                t = own(at, V, N, Q, Z, d, i)
                q = Q[t, k]
                if e == 0:
                    score += .06
                else:
                    x0, x1, y0, y1 = 1e9, -1e9, 1e9, -1e9
                    for a in range(e):
                        x0, x1 = min(x0, out[a, 0]), max(x1, out[a, 0])
                        y0, y1 = min(y0, out[a, 1]), max(y1, out[a, 1])
                    score += x0 - q[0] + q[1] - x1 + y0 - q[2] + q[3] - y1
                put(V, N, t, k, out, e)
                changed = True
            if changed:
                if not refresh(V, N, Q, Z, t):
                    return True
                todo[i] += score / bins
        if step % 6 == 5 and lines(at, Z, V, N, Q, d, most, todo, tmp, out):
            return True
    return lines(at, Z, V, N, Q, d, most, todo, tmp, out)


@njit(cache=True)
def choose(at, V, N, Q, Z, d, seats, side, pick):
    """A line and the ``seats`` tiles closest to cutting long chords from it.

    Only a heuristic. Returns (axis, v, loss) and fills pick; axis -1 if there is none.
    """
    n = at.shape[1]
    best, axis, line = 1e9, -1, 0.0
    cost, who = np.zeros(seats), np.zeros(seats, np.int64)
    for ax in (0, 1):
        for stage in range(2):
            mid = line
            if stage and axis != ax:
                break
            count = int(side * 40) if stage == 0 else 33
            for c in range(1, count):
                v = c / 40 if stage == 0 else mid + (c - 17) * .0015
                cost[:] = 9.0
                for i in range(n):
                    s = at[d, i]
                    z = Z[s]
                    if z[2 * ax] - .5 >= v or z[2 * ax + 1] + .5 <= v:
                        continue
                    e = 0.0
                    if not z[4 + 2 * ax] <= v <= z[5 + 2 * ax]:
                        area = 0.0
                        for k in range(B):
                            if N[s, k]:
                                q = Q[s, k]
                                x0, x1 = q[2 * ax], q[2 * ax + 1]
                                off = max(0, v - DEPTH[k] - x0) + max(0, x1 - v - DEPTH[k])
                                area += 1
                                e += min(1.0, off / (x1 - x0 + 1e-9))
                        e = e / area + .065
                    if e < cost[seats - 1]:
                        r = seats - 1
                        while r and e < cost[r - 1]:
                            cost[r], who[r] = cost[r - 1], who[r - 1]
                            r -= 1
                        cost[r], who[r] = e, i
                loss = cost.sum() + cost[seats - 1]
                if loss < best and cost[seats - 1] < 1.05:
                    best, axis, line = loss, ax, v
                    pick[:] = who
    return axis, line, best


@njit(cache=True)
def start(at, d, todo):
    at[d] = at[d - 1]
    todo[:] = 0


@njit(cache=True)
def halve(at, V, N, Q, Z, d, i, o, v, sign, tmp, out):
    """Keep the poses of tile i with centre on one side of the line at v. False: none is left."""
    s = own(at, V, N, Q, Z, d, i)
    for k in range(B):
        if N[s, k]:
            e = clip(V[s, k], N[s, k], sign * (1 - o), sign * o, sign * v + EPS, tmp, out)
            if e >= 0:
                put(V, N, s, k, out, e)
    return refresh(V, N, Q, Z, s)


@njit(cache=True)
def room(at, N, Q, d):
    """Sum over tiles of the logarithm of the room left: area of the boxes, added over the bins."""
    total = 0.0
    for s in at[d]:
        a = 0.0
        for k in range(B):
            if N[s, k]:
                q = Q[s, k]
                a += (q[1] - q[0] + .002) * (q[3] - q[2] + .002)
        total += math.log(a)
    return total


@njit(cache=True)
def widest(at, V, N, Q, Z, d, most, todo, tries, rate, small, work):
    """The tile and axis to halve. Only a heuristic: trials run in the last layer.

    Of the ``tries`` widest, it takes the one that leaves the least work, if a tree grows like
    exp(rate * room).
    """
    n, trial = at.shape[1], DEEP - 1
    width = np.zeros(2 * n)
    for j in range(n):
        z = Z[at[d, j]]
        width[2 * j], width[2 * j + 1] = z[1] - z[0], z[3] - z[2]
    order = np.argsort(-width)
    if tries < 2:
        return order[0] // 2, order[0] % 2
    before, best, pick = room(at, N, Q, d), 1e300, order[0]
    for c in order[:tries]:
        if width[c] < .3 * width[order[0]]:
            break
        i, o = c // 2, c % 2
        z = Z[at[d, i]]
        v, left = (z[2 * o] + z[2 * o + 1]) / 2, 0.0
        for sign in (1.0, -1.0):
            at[trial] = at[d]
            todo[:] = 0
            todo[i] = 1
            if (halve(at, V, N, Q, Z, trial, i, o, v, sign, work[0], work[1])
                    and not squeeze(at, V, N, Q, Z, trial, most, todo, 8, small, work)):
                left += math.exp(rate * (room(at, N, Q, trial) - before))
            if left >= best:
                break
        if left < best:
            best, pick = left, c
            if left == 0:
                break
    return pick // 2, pick % 2


@njit("i8(i8, i8[:,::1], f8[:,:,:,::1], i8[:,::1], f8[:,:,::1], f8[:,::1], i8, f8, i8[::1],"
      "Tuple((f8[:,::1], f8[:,::1], f8[:,::1], f8[::1], f8[::1], f8[:,::1])), f8[::1])",
      cache=True)
def search(d, at, V, N, Q, Z, seats, side, info, work, opts):
    """0 if the state at depth d is refuted, 1 if it stays open."""
    tmp, out = work[0], work[1]
    n = at.shape[1]
    info[0] += 1
    info[1] = max(info[1], d)
    if info[0] > info[2] or d + 2 >= DEEP:
        return 1
    most = seats - 1
    todo = np.zeros(n)
    pick = np.zeros(seats, np.int64)
    axis, v, loss = choose(at, V, N, Q, Z, d, seats, side, pick)
    if axis < 0 or loss > opts[0] or d % 3 == 2:
        todo[:] = 1
        if squeeze(at, V, N, Q, Z, d, most, todo, 6 * n, opts[2], work):
            return 0
        axis, v, loss = choose(at, V, N, Q, Z, d, seats, side, pick)
    if axis < 0 or loss > opts[1] or d >= 10:                        # halve the tile with most room
        i, o = widest(at, V, N, Q, Z, d, most, todo, int(opts[3]), opts[4], opts[2], work)
        z = Z[at[d, i]]
        v = (z[2 * o] + z[2 * o + 1]) / 2
        info[3] += 1
        for sign in (1.0, -1.0):
            start(at, d + 1, todo)
            if not halve(at, V, N, Q, Z, d + 1, i, o, v, sign, tmp, out):
                continue
            todo[i] = 1
            if squeeze(at, V, N, Q, Z, d + 1, most, todo, 2 * n, opts[2], work):
                continue
            if search(d + 1, at, V, N, Q, Z, seats, side, info, work, opts):
                return 1
        return 0
    info[4] += 1
    touched = np.zeros(n)
    for c in range(seats - 1, -1, -1):                    # the least certain tile first
        i = pick[c]
        z = Z[at[d, i]]
        if z[4 + 2 * axis] <= v <= z[5 + 2 * axis]:
            continue
        for lower in (True, False):
            start(at, d + 1, todo)
            todo[:] = touched
            s = own(at, V, N, Q, Z, d + 1, i)
            _, alive = crop(at, V, N, Q, Z, d + 1, i, axis, v if lower else -1e9,
                            1e9 if lower else v, tmp, out)
            if not alive:
                continue
            todo[i] = 1
            if squeeze(at, V, N, Q, Z, d + 1, most, todo, 2 * n, opts[2], work):
                continue
            if search(d + 1, at, V, N, Q, Z, seats, side, info, work, opts):
                return 1
        if not central(at, V, N, Q, Z, d, i, axis, v, tmp, out):
            return 0
        touched[i] = 1
    for c in range(seats):                                # all must now cut long chords
        z = Z[at[d, pick[c]]]
        if not z[4 + 2 * axis] <= v <= z[5 + 2 * axis]:
            return 1
        for b in range(c):
            if pick[b] == pick[c]:
                return 1
    return 0


def first_polygons(marks, side, rho=.5):
    """For each mark, every pose that owns it: V, N as above.

    Every tile has a mark within rho of its centre, along both of its sides.
    """
    marks = np.asarray(marks, float)
    n = len(marks)
    V, N = np.zeros((n, B, MAXV, 2)), np.zeros((n, B), np.int64)
    tmp, out = np.zeros((4 * MAXV, 2)), np.zeros((8 * MAXV, 2))
    for i, m in enumerate(marks):
        near = [z for j, z in enumerate(marks) if j != i and np.hypot(*(z - m)) < 1.9]
        for k in range(B):
            r, e = WALL[k], math.sqrt(2) * rho + EPS
            x0, x1 = max(r, m[0] - e) - EPS, min(side - r, m[0] + e) + EPS
            y0, y1 = max(r, m[1] - e) - EPS, min(side - r, m[1] + e) + EPS
            if x0 > x1 or y0 > y1:
                continue
            p, size = np.array([(x0, y0), (x1, y0), (x1, y1), (x0, y1)]), 4
            bans = []
            for j in range(4):
                v = [DIRS[(k + a + j * B) % R] for a in (0, 1)]
                # v.(p - m) <= rho holds for one of the two ends
                bans.append([(-u[0], -u[1], -u @ m - rho) for u in v])
                for z in near:
                    if min(u @ (z - m) for u in v) <= 1e-9:
                        continue
                    # v.(p - m) <= w.(p - z) for another side w, at one of the two ends
                    bans.append([(*(w - u), w @ z - u @ m) for a, u in enumerate(v)
                                 for w in [DIRS[(k + a + (j + o) * B) % R] for o in (1, 2, 3)]])
            for f in [np.array(b) for b in bans] * 3:
                f[:, 2] -= 4 * EPS
                got = carve(p, size, f, len(f), 0, tmp, out)
                if got == 0:
                    size = 0
                    break
                if got > 0:
                    p, size = out[:got].copy(), got
            N[i, k], V[i, k, :size] = size, p[:size]
    return V, N


def classes(marks, side, unused):
    """Sets of unused marks, one from each class under the reflections of the container."""
    from itertools import combinations
    at = {tuple(round(c, 6) for c in m): i for i, m in enumerate(marks)}
    flip = [[at[(round(side - x, 6), round(y, 6))] for x, y in marks],
            [at[(round(x, 6), round(side - y, 6))] for x, y in marks]]
    seen, out = set(), []
    for s in combinations(range(len(marks)), unused):
        if s in seen:
            continue
        a = tuple(sorted(flip[0][i] for i in s))
        b = tuple(sorted(flip[1][i] for i in s))
        c = tuple(sorted(flip[1][i] for i in a))
        seen.update((s, a, b, c))
        out.append(s)
    return out


def refute(base, unused, seats, side, nodes=100_000, opts=OPTS):
    """(refuted, info). ``base`` comes from first_polygons.

    ``opts``: the two losses that decide between a line and halving a tile, the least change worth
    passing on, and for the halving how many tiles to try out first (0: take the widest) and at what
    rate. None of them can close a case that should stay open.
    """
    keep = [i for i in range(len(base[0])) if i not in unused]
    n = len(keep)
    V = np.zeros((DEEP * n, B, MAXV, 2))
    N = np.zeros((DEEP * n, B), np.int64)
    Q, Z = np.zeros((DEEP * n, B, 4)), np.zeros((DEEP * n, 8))
    at = np.zeros((DEEP, n), np.int64)
    at[0] = np.arange(n)
    V[:n], N[:n] = base[0][keep], base[1][keep]
    info = np.array([0, 0, nodes, 0, 0], np.int64)
    if not all([refresh(V, N, Q, Z, s) for s in range(n)]):
        return True, info
    work = (np.zeros((4 * MAXV, 2)), np.zeros((8 * MAXV, 2)), np.zeros((B, R)), np.zeros(R),
            np.zeros(R), np.zeros((R, 3)))
    todo = np.ones(n)
    if squeeze(at, V, N, Q, Z, 0, seats - 1, todo, 20 * n, opts[2] / 8, work):
        return True, info
    return search(0, at, V, N, Q, Z, seats, side, info, work, np.array(opts)) == 0, info


def rows43(side):
    """45 marks in seven rows, for a container of the given side in the middle of side 7."""
    e = (7 - side) / 2
    return [((.5 + i if r % 2 else 1.0 + i) - e, h - e)
            for r, h in enumerate((.902, 1.768, 2.634, 3.5, 4.366, 5.232, 6.098))
            for i in range(6 + r % 2)]
