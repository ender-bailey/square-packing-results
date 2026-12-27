# General theorems in Lean

These hold for every size at once. They say what squares near a full `k` by `k` grid can and can't gain by tilting. **None of them solves an open case, and none gives a record packing.**

Lean's kernel checks all of it, with its three standard axioms and without `native_decide`. One theorem, `tilt_bound`, has an extra assumption, named below. Nobody outside the project has reviewed
the statements. We looked for earlier versions mostly by searching for words, so "not found" below is weak evidence and doesn't mean new.

`ε` and `θ` are in radians, `L` is the side of the container, and tilts are counted up to quarter turns.

## How many cells must stay empty before small tilts help?

A `k` by `k` grid is full with `k²` squares. Let `m` be the least whole number with `k ≤ m² + m + 1`.

| Theorem | Says |
| --- | --- |
| `fewest_holes` | For `k ≥ 2`, `k² − k − m` squares, all turned by a small `θ`, fit in side `k − θ + (k + 3)θ²`, for `4(k + 1)θ ≤ 1`. With more squares than that, tilts up to `ε` leave the side at `k − 3k²ε²` or more, for `9kε ≤ 1` |
| `least_holes`, `loosening_holes` | The same count for patterns of cells: the smallest pattern of holes that lets the grid turn has exactly `k + m` holes |
| `loosened`, `beats_grid` | The packings behind it |

So small tilts save a length in proportion to the tilt exactly when at least `k + m` cells are empty.

*Earlier work:* the count was not found elsewhere. **As packings these are not records.** With larger tilts far fewer squares have to go, of the order `k^(3/8)` by results of Ryu, Hosono and Karakuş, and
[Hosono's packings](https://github.com/wand125/square-packing/tree/main/problems/square-deficiency/small) lose fewer than `k + m` squares at every `k` from 15 to 1,000.

## How much can be gained with fewer empty cells?

Then the gain has the order `ε²`.

| Theorem | Squares | Says |
| --- | --- | --- |
| `side_ge` | `k² − k`, `k ≥ 2` | `L ≥ k − 3k²ε²`, for `9kε ≤ 1` |
| `small_tilts` | `k² − k − 1`, `k ≥ 3` | Upright or tilted by exactly `t`, they fit in side `k − t² + kt³`, for `0 < t ≤ 1/(2k)` |
| `linear_gain` | `k² − k − 1`, `k ≥ 3` | Tilted by at most `ε`, they fit in side `k − kε²/27`, for `0 < ε ≤ 1/(20k)` |
| `few_holes` | `k² − k − m`, any `m ≥ 1` with `k > m² + m + 1` | `L ≥ k − 2k²ε²`, for `2kε ≤ 1` |
| `more_holes` | the same | `L ≥ k − 4(m + 1)(k − 1)ε²`, for `2kε ≤ 1` |
| `tilt_bound` | `k² − k − 1` | `L ≥ k − (9k + 5)ε²/4`, for `9kε ≤ 1`, **if `Cornered (k − 1)` holds** |

In `few_holes` and `more_holes`, `m` is any number that meets the condition, not the least one of the section above. By `linear_gain` and `more_holes`, the most that can be saved for a fixed `m` grows like `kε²`.

**The assumption in `tilt_bound`.** `Cornered (k − 1)` says that every arrangement of `k² − k − 1` upright squares in side `k`, without a full row or column, has a corner that blocks it. For `k ≥ 10` we have a proof by hand and with a
solver. It is not in Lean and not published here. For `k = 4` to 9 the assumption is false, so there the theorem says nothing.

*Earlier work:* for 30 squares (`k = 6`, `k² − k`) Joost de Winter has a much stronger bound than `side_ge`, `6 − T²/4` for slopes up to `T ≤ 1/12`, and shows that small enough tilts gain nothing
([issue 1364](https://github.com/jlevy/squares/issues/1364)). For the other rows nothing was found.

## Near the grid

| Theorem | Says |
| --- | --- |
| `near_grid` | If `k² − k` squares fit in side `L < k` and `9kε ≤ 1`, every centre is within `9kε/8` of a cell's centre in both directions, no two share a cell, and each row and column has one hole |
| `exists_opposingPair` | Every pattern with one hole in each row and column has two filled cells touching at a corner that point away from their holes in opposite directions |
| `first_order` | For the same `k² − k` squares and any `a > 0`, `L ≥ k − aε` once `ε` is small enough |
| `bend`, `bend_short`, `spread`, `slack_le` | How far the heights in one row can differ, at any tilts. The loss of a square is `1 − cos t − sin t + 2 sin t cos t`, and the `k − 1` largest losses bound the difference |
| `one_per_cell` | If those losses add up to less than `1/√2 + (k − L)`, the squares fill a grid with one hole in each row and column |
| `all_blocked`, `near_cells`, `one_extra_hole` | For `k ≥ 8`, `k² − k − 1` or more squares, each with tilt at most `ε` and within `D` of the centre of its own cell (both at most 1/8): `L ≥ k − (k − 1)(2Dε + 3ε²/2) − ε²/2` |

*Earlier work:* **the main ideas are Joost de Winter's**, for 30 squares: the loss of a square, the groups of `k − 1`, one hole in each row and column, and the opposing pairs. This extends his argument to every `k`. The unit-chord test
goes back to wlo2 ([issue 1132](https://github.com/jlevy/squares/issues/1132)) and to the wall-strip lemma of Stromquist and Nagamochi. [Evan Daniel](https://github.com/evand/square-packing/tree/main/lean/Sqpack) had the same chord depth in Lean
before (`ChordLine.lean`), and also the case of a full row (`ChainLocalMin.lean`).

## What a tilted square costs, at any tilt

Take `k² − k` squares in side `L < k` and the `k − 1` horizontal lines at distance 1 from each other, placed symmetrically around the middle. An upright square meets exactly one of them, in length 1 (`upright_once`). A tilted square
saves 1 minus the lengths it cuts from them.

| Theorem | Says |
| --- | --- |
| `exact_budget` | Empty length on these lines = what the tilted squares save − `(k − 1)(k − L)` |
| `saving_le`, `chords_ge` | One square saves at most `3 − 2√2`, about 0.1716 |
| `gain_le`, `bare_lines` | So `(k − 1)(k − L) ≤ 0.1716 T` for `T` tilted squares, and at most `0.1716 T` of the lines meet no tilted square |
| `gaps_ge`, `whole_units`, `price` | The same count in whole units, line by line |
| `chord_formula`, `block_saving`, `block_saving_le` | A block of tilted squares saves only at its four corners, at most `1/(4 sin t cos t)`, whatever its size |
| `corner_cost`, `lone_square`, `not_all_alone` | Call a tilted square alone if two of the lines in each direction meet it on its slanted parts and have an upright square or a wall next to it on both sides. Such a square costs more than it saves. Below side `k`, some tilted square is not alone |

*Earlier work:* this starts from Hakan Karakuş's exact count of the lengths on one line
([*The cost of shrinking a perfectly tiled square*](https://github.com/Hakkush-07/square-packing/blob/main/papers/the-cost-of-shrinking-a-perfectly-tiled-square.tex)). The chord formula is also in de Winter's notes. The sum over the lines, the
saving of a block and `not_all_alone` were not found.

## Pushing the upright squares onto a grid

`push_across`, `push_upwards`, `push_both`, `hole`, `room`, `exists_factor`, `packing_hole`: the upright squares of a packing can be pushed to whole distances from the walls, except those stuck between tilted ones. If all of them can, and `k − 1 < L < k`, then `k² − k` squares with
`T` tilted ones leave a hole of exactly `T + k` cells that meets every row and column. Squares of small tilt can be counted as upright. *Earlier work:* pushing pieces to a wall is a standard idea. This use was not found.

## Steps

- `sides`, `pair_rule`, `P_rule`, `row_packing`, `row_right`, `column_packing`, `column_top`: **the rules are Joost de Winter's**, from his work on [30 squares](https://github.com/JoostdeWinter/square-packing/tree/main/s30_proof). The Lean proofs
  were made here without his text.
- `budget`: the sum of `cos t − sin t` over all squares is at most `(k − 1)L`. A short consequence of Karakuş's count.
- `upright_count`, `tilted_count`: the usual count with a lattice of points.

Names such as "Result 5" or "Theorem 4" in the files are numbers from our own notes.

## Left out

Our theorems on two crossing strips are known: Evan Daniel [proved a slightly stronger count in Lean](https://github.com/evand/square-packing/blob/main/lean/Sqpack/RyuLayers.lean) in October 2026.

## Check it

Install [elan](https://github.com/leanprover/elan). The first build downloads Lean 4.36.0, Mathlib and Michael Li's project, several gigabytes in all.

```sh
cd lean-general
lake exe cache get
lake build
```

It took about 10 minutes on four cores. The last lines list the axioms of each theorem. They should be `propext`, `Classical.choice` and `Quot.sound` only, or fewer. The assumption of `tilt_bound` is part of its statement, so it isn't in that list.

## Credit

Ender Bailey using Claude Opus 5.6. The definition of a packing, `Sq26.IsPacking`, is Michael Lingzhi Li's
([packing-26-unit-squares](https://github.com/MichaelLLi/packing-26-unit-squares)), and `Marks/Overlap.lean` is adapted from his project ([MIT licence](../LICENSE.Li)). The earlier work above was read on 27 December 2026, in Karakuş's
repository at `5debee2`, de Winter's at `d195a28`, Daniel's at `9f54954` and Hosono's at `e2c24ca`.
