"""Check that every unit square inside a square of side 7 contains one of the 45 marks.

A pose is a centre (x, y) and an angle. A box of poses passes if

* a row of marks at height h has |h - y| <= (c + s)/2 - c s throughout. The row then cuts
  a chord of length at least 1 from the tile, inside [0, 7], and marks at 1, ..., 6 or at
  1/2, ..., 13/2 meet every such chord; or
* for two marks at distance at most 1, the line through them passes within the same
  distance of every centre, and the foot of the centre lies between the marks. The tile then
  cuts a chord of length at least 1 that holds the foot, so it holds one of the marks; or
* one mark lies in the tile for every pose of the box.

Other boxes are cut in two. Floating point, with a margin far above its rounding error.
"""
import math

import numpy as np
from numba import njit

MARGIN = 1e-9


@njit(cache=True)
def depth(a0, a1):
    """Lines this close to the centre cut chords >= 1, for angles a0..a1 to a side."""
    turn = math.floor(a0 / (math.pi / 2)) * math.pi / 2
    a0, a1 = a0 - turn, a1 - turn
    if a1 > math.pi / 2:                                  # the range holds a side direction
        a1, a0 = max(a1 - math.pi / 2, math.pi / 2 - a0), 0.0
    # (c + s)/2 - c s falls as c + s grows, and c + s is largest at 45 degrees.
    a = math.pi / 4 if a0 <= math.pi / 4 <= a1 else \
        (a0 if abs(a0 - math.pi / 4) < abs(a1 - math.pi / 4) else a1)
    return (math.cos(a) + math.sin(a)) / 2 - math.cos(a) * math.sin(a)


@njit(cache=True)
def cover(marks, heights, least=1e-5):
    """(boxes, None) if all poses pass, else (boxes, a pose in a box too small to cut)."""
    stack = np.zeros((400, 6))
    # Reflections keep the marks, so centres in one quarter of the container are enough.
    stack[0] = np.array([.5, 3.5, .5, 3.5, 0, math.pi / 2])
    top, boxes = 1, 0
    while top:
        top -= 1
        x0, x1, y0, y1, a0, a1 = stack[top]
        boxes += 1
        # c + s is concave on [0, 90 degrees].
        reach = min(math.cos(a0) + math.sin(a0), math.cos(a1) + math.sin(a1))
        if x1 < reach / 2 - MARGIN or y1 < reach / 2 - MARGIN:
            continue                                      # outside the container
        long = depth(a0, a1)
        good = False
        for h in heights:
            good |= max(abs(h - y0), abs(h - y1)) <= long - MARGIN
        if not good:
            x, y, a = (x0 + x1) / 2, (y0 + y1) / 2, (a0 + a1) / 2
            dx, dy, da = (x1 - x0) / 2, (y1 - y0) / 2, (a1 - a0) / 2
            c, s = math.cos(a), math.sin(a)
            for m in range(len(marks)):
                u, v = marks[m, 0] - x, marks[m, 1] - y
                if abs(u) + abs(v) > 1.6:
                    continue
                # Moving the centre by (dx, dy) and turning by da shifts both coordinates
                # by at most this much.
                slip = math.hypot(dx, dy) + (math.hypot(u, v) + math.hypot(dx, dy)) * da
                if max(abs(c * u + s * v), abs(c * v - s * u)) + slip <= .5 - MARGIN:
                    good = True
                    break
                for n in range(m):
                    ex, ey = marks[n, 0] - marks[m, 0], marks[n, 1] - marks[m, 1]
                    size = math.hypot(ex, ey)
                    if size > 1 - MARGIN:
                        continue
                    ex, ey = ex / size, ey / size
                    foot = -(u * ex + v * ey)             # measured from mark m
                    fs, os = abs(ex) * dx + abs(ey) * dy, abs(ey) * dx + abs(ex) * dy
                    if fs + MARGIN <= foot <= size - fs - MARGIN:
                        b = math.atan2(ey, ex)
                        if abs(u * ey - v * ex) + os <= depth(a0 - b, a1 - b) - MARGIN:
                            good = True
                            break
                if good:
                    break
        if good:
            continue
        wide = max(x1 - x0, y1 - y0, a1 - a0)
        if wide < least or top + 2 > len(stack):
            return boxes, ((x0 + x1) / 2, (y0 + y1) / 2, (a0 + a1) / 2)
        k = 0 if x1 - x0 == wide else 2 if y1 - y0 == wide else 4
        box = np.array([x0, x1, y0, y1, a0, a1])
        mid = (box[k] + box[k + 1]) / 2
        stack[top] = box
        stack[top, k + 1] = mid
        stack[top + 1] = box
        stack[top + 1, k] = mid
        top += 2
    return boxes, None
