# Lower bounds from marks

`check-marks 6.95` shows that 43 unit squares do not fit in a square of side below 6.95.
The argument is the unused-marks method. Credit is at the end.

## Argument

Suppose 43 unit squares fit in a side below `S`, with `S` at most 7. Spread the centres by the
ratio of the sides and keep every square at unit size. The squares, now called tiles, lie in
side `S` and no two of them touch.

1. **Marks.** `rows43` lists 45 points. `cover.py` shows that every unit square in side 7
   contains one, so this also holds for side `S` placed in the middle of side 7.
2. **Owners.** Each tile owns the mark nearest its centre, measured by the larger of the two
   distances along the tile's sides. Some mark lies in the tile, so that distance is at most 1/2
   and the owned mark lies in the tile too. Tiles are disjoint, so owners differ and exactly
   two marks are unused. `classes` lists the 990 pairs up to the reflections of the
   container: 269 cases. Reflecting a packing reflects its owners.
   With `--squares 42` three marks are unused, which gives 14,190 triples in 3,611 cases.
   With 41 squares four are unused, which gives 148,995 sets in 37,526 cases. The rest of
   the argument does not change.
3. **Possible poses.** Angles modulo 90 degrees are split into 64 bins. For each tile and
   bin the program keeps a convex polygon that contains every possible centre. If no bin of
   a tile has a centre left, the case is closed.
4. **Lines.** The container cuts any horizontal or vertical line in length `S`, at most 7.
   Seven separate tiles cannot each cut length 1 from it. A tile at angle `a` cuts at least 1
   exactly when the line is within `(c + s)/2 - c s` of its centre, where `c = cos a` and
   `s = sin a` for `a` in [0, 90] degrees.
5. **Search.** Pick a line and seven tiles. One of them fails to cut length 1, so its centre
   is too low or too high. Branch on the first tile that fails, with all earlier ones cutting
   at least 1. Some branches instead halve the range of one centre.

## Rules between grid angles

Let `W` be the bin width and `d(g)` the direction at angle `g W`. A direction `d` in a bin is
`p d(g) + q d(g + 1)` with `p, q >= 0`, and taking the product with the middle of the bin
gives `(p + q) cos(W/2) <= 1`. So, for any numbers `u, v`,

> if `d(g).z < u` and `d(g+1).z < v`, then `d.z < p u + q v`.                    (1)

**Pairs.** Two separate unit squares have a separating line along a side of one of them. Let
`d` be that side's outward normal, pointing from tile 1 (centre `x`, bin `i`) to tile 2 (centre
`y`, bin `k`). Then `d.(y - x) > 1/2 + h(d)`, where `h` is the half width of the other tile.
Set `C = cos(W/2)`.

- `1/2 >= (p + q) C / 2` by the bound above.
- If the bins differ, no side direction of the other tile lies strictly between the two grid
  directions, so one corner gives its half width throughout and `h(d) = p h(d(g)) +
  q h(d(g+1))`. Between grid angles the half width of a tile is concave in its angle, so
  `HALF`, the lesser value at the ends of the bin, bounds it from below.
- If the bins agree, `h(d) >= 1/2 >= (p + q) C / 2`.

By (1), at one of the two grid directions `d(g).y` is at least the least `d(g).x` over the
polygon of `x`, plus `C/2`, plus `HALF` or `C/2`. `planes` takes the least such limit over all
bins and both kinds of normal. If `y` misses every limit, the pose is impossible. The set of
such `y` is an open convex region, and `carve` keeps the hull of the rest.

**First polygons.** The same step gives the owner rules. The owned mark `m` lies in the tile:
`d.(y - m) <= 1/2 <= (p + q)/2` for each side normal `d`, so `d(g).(y - m) <= 1/2` at one end.
It is also no further than any other mark `z`: for each normal `d` some normal `e` has
`d.(m - y) <= e.(z - y)`, and the same must hold at one end of the bin.

**Which split comes next** is free, because the two parts always cover the tile. With the option `tries`, `widest` carries out several
halvings in a spare layer of the search, looks how much room is left, and throws the layer away. Only its choice of tile
and axis is used.

## Rounding

The search uses floating point. Every rule is weakened by at least `EPS = 1e-8`. The claim kept
throughout is that each possible centre lies within `r` of its polygon, where `r` is far below
`EPS`. Reading a limit from such a polygon is wrong by at most about `r`, which `EPS` absorbs. If a
possible centre is outside the removed region by `EPS`, then so is the nearest point of the
polygon, and it is kept. So a step adds only its own rounding, about 1e-15, to `r`, and a
polygon goes through far fewer than a million steps.

This is an argument about floating point and not a check in exact arithmetic. The first
program, below, rounds outwards in integers.

## Two programs

[`check43`](../../check43) holds an earlier program
for the same argument, adapted from Joost de Winter's code for n = 31. This one shares no code
with it: it is written in Python from the argument above, with its own proof of the mark
claim, pair limits, class list and polygons. Its author had read the first program, and took
its rules for picking the next branch. A bad choice there can only leave a case open.

## Credit

Marks: Wolfram Bentz. Vacancies and lines: wlo2. Pair rule: Mira Cult. The line search and the
first program: Joost de Winter. The versions for 43 were written by Claude (Anthropic).
