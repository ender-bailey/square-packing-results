# Lean proof that 42 unit squares do not fit in side 6.94

| Theorem | Says |
| --- | --- |
| `Marks.N42.not_packs` | `¬ Sq26.Packs 42 (347 / 50)`: 42 unit squares, turned or not, do not fit without overlap in a square of side 6.94 |
| `Marks.N42.side_gt` | If 42 unit squares fit in a square of side `L`, then `L > 6.94` |

**This is for 6.94, not 6.95.** The bound of 6.95 rests on the two programs in the [main README](../README.md#41-and-42-squares). The case is open: the best known side is 7.

## What it rests on

- Lean's kernel, its three standard axioms, Mathlib, and the definition `Sq26.Packs` from
  [Michael Li's project on 26 squares](https://github.com/MichaelLLi/packing-26-unit-squares) (`Sq26Lean/Defs.lean`).
- **Lean's compiler as well.** The computations use `native_decide` 365 times: once for each of the 362 case files and three times for the marks, their symmetries and
  the list of cases. The proof that the checker is correct (`Marks/`) does not use it.
- Not on the Python scripts or the tree files. Lean recomputes every step, and a wrong tree is rejected.

Nobody outside the project has reviewed it.

## Check it

Install [elan](https://github.com/leanprover/elan). The first build downloads Lean 4.36.0, Mathlib and Li's project, several gigabytes in all.

```sh
cd lean-42
curl -LO https://github.com/ender-bailey/square-packing-results/releases/download/lean-trees-42/trees-42.tar.xz
sha256sum -c trees-42.sha256
tar xf trees-42.tar.xz -C Cases/N42/Trees      # 362 files, 494 MB
lake exe cache get
lake build Marks                               # the proof that the checker is correct
lake build Cases.N42.Core Cases.N42.Trees.T361 # the marks, and one file of 11 cases
lake build Cases.N42.Side                      # everything
```

The last line took about 85 processor hours in our run. It can be stopped and started again, and `LEAN_NUM_THREADS` limits the number of files at a time.
It ends with the list of axioms.

**What we ran.** The whole proof was built once, on one computer, with the same Lean files and a build file that found Mathlib and Li's project on disk. From this folder, on a second computer, we built
`Marks`, `Cases.N42.Core` and the case files T004, T200 and T361 (23 of the 3,611 cases). All were accepted. There we also checked that `not_packs` follows once all 362 files are accepted, so no case is missing from the list. **We have not repeated the whole
replay from this folder.**

## The method

45 marks are placed so that every unit square in the container has one near its centre. Squares that do not overlap have different marks, so 42 squares leave three marks unused. That gives 3,611
cases up to reflection. In each case two rules shrink the region where each square can be: two squares must not overlap, and seven squares cannot each cut a chord of length 1 from one
line shorter than 7. A Python search writes a tree of such steps for each case, and Lean replays it.

It is the same argument as in the two programs, written and checked separately. The marks here are moved toward the centre by a factor of 0.9995.

| Files | Contents |
| --- | --- |
| `MarksCheck/` | The checker, in whole numbers |
| `Marks/` | The proof that it is correct, for any number of squares, side and marks (`Board.not_packs` in `General.lean`) |
| `Cases/N42/` | The marks, the cases and the final theorems |
| `gen/`, `boards/42.json` | The scripts that write the trees and the case files (numpy and numba) |

## Credit

The statement, the framework that reduces a packing to cases, the angle grid, the rules for the starting regions and the check that every square covers a mark are Michael Lingzhi Li's.
`Marks/Overlap.lean` is adapted from the same project ([MIT licence](../LICENSE.Li)). Marks with lines go back to Joost de Winter's proof for 31 squares. Yubin Kim used 45 marks
with three unused for 42 before us. The checker in `MarksCheck/`, its correctness proof and the trees were written by Claude Opus 5.6 (Anthropic) in a project of Ender Bailey.
