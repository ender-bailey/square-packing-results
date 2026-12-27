"""Drop the steps of a tree that its ends do not depend on (tile by tile)."""
import sys
import numpy as np
from numba import njit


@njit(cache=True)
def slim(t, m, out):
    """t[1..m] is the tape. Returns the start of the slim tape in out, which is filled from the end."""
    # index of each operation, read forwards
    at = np.zeros(m // 2 + 2, np.int64)
    k, p = 0, 1
    while p <= m:
        at[k] = p
        k += 1
        c = t[p]
        if c == 0: p += 3 + t[p + 2]
        elif c == 1:
            q = p + 5 + t[p + 4]
            p = q + 1 + t[q]
        elif c in (2, 3): p += 4
        elif c == 4: p += 2
        else: p += 4 + t[p + 3]
    o = len(out)
    # needed sets of finished subtrees, the first child on top; with the place where each ends
    need, stop = np.zeros(4000, np.int64), np.zeros(4000, np.int64)
    top = 0
    before = o
    for a in range(k - 1, -1, -1):
        p = at[a]
        c = t[p]
        if c == 4:
            need[top], stop[top] = 1 << t[p + 1], o
            top += 1
            o -= 2
            out[o], out[o + 1] = 4, t[p + 1]
        elif c == 5:
            n = t[p + 3]
            s = 0
            for i in range(n): s |= 1 << t[p + 4 + i]
            need[top], stop[top] = s, o
            top += 1
            o -= 4 + n
            for i in range(4 + n): out[o + i] = t[p + i]
        elif c == 0:
            s, n = need[top - 1], 0
            for i in range(t[p + 2]):
                if s >> t[p + 3 + i] & 1:
                    n += 1
                    o -= 1
                    out[o] = t[p + 3 + i]
            if n:
                o -= 3
                out[o], out[o + 1], out[o + 2] = 0, t[p + 1], n
                need[top - 1] = s | 1 << t[p + 1]
        elif c == 1:
            s, n = need[top - 1], 0
            six = t[p + 4]
            q = p + 5 + six
            for i in range(t[q]):
                if s >> t[q + 1 + i] & 1:
                    n += 1
                    o -= 1
                    out[o] = t[q + 1 + i]
            if n:
                o -= 1
                out[o] = n
                for i in range(six):
                    s |= 1 << t[p + 5 + i]
                    o -= 1
                    out[o] = t[p + 5 + i]
                o -= 5
                for i in range(5): out[o + i] = t[p + i]
                need[top - 1] = s
        else:
            w = 3 if c == 2 else 2
            i = t[p + 1]
            pick = -1
            for z in range(w):                            # a child that never uses the branch
                if not need[top - 1 - z] >> i & 1: pick = z
            if pick >= 0:
                hi = o if pick == 0 else stop[top - pick]
                lo_end = stop[top - 1 - pick]
                new, end = need[top - 1 - pick], stop[top - w]
                n = lo_end - hi
                for z in range(n): out[end - 1 - z] = out[lo_end - 1 - z]
                o = end - n
                top -= w - 1
                need[top - 1], stop[top - 1] = new, end
            else:
                s = 0
                for z in range(w): s |= need[top - 1 - z]
                end = stop[top - w]
                top -= w - 1
                need[top - 1], stop[top - 1] = s, end
                o -= 4
                for z in range(4): out[o + z] = t[p + z]
    assert top == 1
    return o


if __name__ == '__main__':
    for f in sys.argv[1:]:
        a = np.array(open(f).read().split(), np.int64)
        u, m = a[0], a[a[0] + 1]
        t = a[u + 1:]
        out = np.zeros(m + 10, np.int64)
        o = slim(t, m, out)
        print(f, m, len(out) - o)
        open(f.replace('.tree', '.slim'), 'w').write(' '.join(map(str, [*a[:u + 1], len(out) - o, *out[o:]])) + '\n')
