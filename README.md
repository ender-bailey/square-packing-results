# Square packing results

`s(n)` is the side of the smallest square that holds `n` unit squares without overlap, rotation allowed.

| Result | Before (26 December 2026) | What it is |
| --- | --- | --- |
| `s(42) >= 6.95` | 6.90, [Yubin Kim](https://github.com/jlevy/squares/issues/1373) | Computer search over 3,611 cases, by two programs |
| `s(42) > 6.94`, in Lean 4 | Weaker than the line above | A [formal proof](lean-42/README.md), which also trusts Lean's compiler |
| `s(41) >= 6.90` | 6.85, [Yubin Kim](https://github.com/jlevy/squares/issues/1373) | Computer search over 37,526 cases, by two programs |
| `s(72) <= 8.999562863581` | 9, the plain grid | A packing with exact rational coordinates |
| `s(1130) <= 33.996683579201` | 34, the plain grid | A packing with exact rational coordinates |
| `s(1198) <= 34.998677588677` | 35, the plain grid | A packing with exact rational coordinates |
| `s(1268) <= 35.991083145649` | 35.997614050819, [Hosono](https://github.com/wand125/square-packing/tree/main/problems/square-deficiency/small) | A packing with exact rational coordinates |
| `s(1340) <= 36.992850807274` | 36.994603469812, [Hosono](https://github.com/wand125/square-packing/tree/main/problems/square-deficiency/small) | A packing with exact rational coordinates |
| `s(1341) <= 36.993564481667` | 37, the plain grid | A packing with exact rational coordinates |
| `s(1415) <= 37.994977308729` | 37.999452801816, [Hosono](https://github.com/wand125/square-packing/tree/main/problems/square-deficiency/small) | A packing with exact rational coordinates |
| `s(1416) <= 37.995008217157` | 38, the plain grid | A packing with exact rational coordinates |
| `s(1492) <= 38.996363794764` | 39, the plain grid | A packing with exact rational coordinates |
| `s(1571) <= 39.998481921499` | 40, the plain grid | A packing with exact rational coordinates |

**No case is solved.** Below the best known packings, a gap remains for 42 (6.95 to 7) and 41 (6.90 to about 6.92670).
Joost de Winter reported an exact check of the packing of 72 with a separate program
([issue 1467](https://github.com/jlevy/squares/issues/1467)). Nobody outside the project has reviewed the bounds for 41 and 42.

Credit: Ender Bailey using Claude Opus 5.6. The work they build on is listed at the end.

## 72 squares

[`n072/n072.cert.json`](n072/n072.cert.json) gives each square by its centre `x`, `y` and `t = tan(angle/2)`, all rational.
[`n072/n072_witness.yaml`](n072/n072_witness.yaml) is the same packing in the Witness/v2 format of the Squares Project, and
[`n072.svg`](n072/n072.svg) is a picture. The checker is exact and needs only Python 3.11:

```sh
PYTHONPATH=src python3 -m verify n072/n072.cert.json
```

The independent checker of the Squares Project,
[`check_rational_witness_independent.py`](https://github.com/jlevy/squares/blob/main/packing/devtools/check_rational_witness_independent.py),
also accepts it.

**In Lean.** [`lean/N072.lean`](lean/N072.lean) proves that 72 unit squares fit in side 8.999562863581. The check runs in Lean's kernel and uses only its three standard
axioms (no `native_decide`). The statement `Sq26.Packs` is [Michael Li's definition](https://github.com/MichaelLLi/packing-26-unit-squares) (MIT), and
[`PackingCheck.lean`](lean/PackingCheck.lean) proves that a list of squares that passes the check is a packing. With [elan](https://github.com/leanprover/elan) installed:

```sh
cd lean && lake exe cache get && lake build
```

This downloads Mathlib. The last lines should list `propext`, `Classical.choice` and `Quot.sound`. The Lean file is written from the certificate by
[`packing_to_lean.py`](lean/packing_to_lean.py), which needs no trust. A Lean checker for rational packings already existed in chelokot's
[Square Packing Archive](https://github.com/chelokot/square-packing-archive) (Apache-2.0), and Evan Daniel's
[repository](https://github.com/evand/square-packing) has had Lean checkers for packings since October 2026. No code was taken from either.

## Nine packings of 1,130 to 1,571 squares

| Squares | Side | Before | Files |
| ---: | ---: | ---: | --- |
| 1,130 | 33.996683579201 | 34 | [Certificate](n1130/n1130.cert.json), [picture](n1130/n1130.svg) |
| 1,198 | 34.998677588677 | 35 | [Certificate](n1198/n1198.cert.json), [picture](n1198/n1198.svg) |
| 1,268 | 35.991083145649 | 35.997614050819 | [Certificate](n1268/n1268.cert.json), [picture](n1268/n1268.svg) |
| 1,340 | 36.992850807274 | 36.994603469812 | [Certificate](n1340/n1340.cert.json), [picture](n1340/n1340.svg) |
| 1,341 | 36.993564481667 | 37 | [Certificate](n1341/n1341.cert.json), [picture](n1341/n1341.svg) |
| 1,415 | 37.994977308729 | 37.999452801816 | [Certificate](n1415/n1415.cert.json), [picture](n1415/n1415.svg) |
| 1,416 | 37.995008217157 | 38 | [Certificate](n1416/n1416.cert.json), [picture](n1416/n1416.svg) |
| 1,492 | 38.996363794764 | 39 | [Certificate](n1492/n1492.cert.json), [picture](n1492/n1492.svg) |
| 1,571 | 39.998481921499 | 40 | [Certificate](n1571/n1571.cert.json), [picture](n1571/n1571.svg) |

**Correction, 27 December 2026.** This page first gave the plain grid as the best known side for the first five counts, and it listed 1,196 and 1,197 below as improved. Both were wrong. We had missed
packings that Hiroaki Hosono (wand125) published on 14 December 2026: 1,268 and 1,340 squares were already below the grid, and his 1,197 squares in side 34.995107519724
are in a shorter side than ours.

Leaving out squares or adding borders of upright squares along two walls gives shorter sides for 17 more counts. The old sides include borders around the packings
in all the sources below.

| Squares | Before | Side | From |
| --- | --- | --- | --- |
| 1,128 and 1,129 | 33.996791 and 33.997893 | 33.996684 | 1,130 |
| 1,266 and 1,267 | 35.995108 and 35.997614 | 35.991084 | 1,268 |
| 1,338 and 1,339 | 36.994603 | 36.991084 | 1,268 and a border |
| 1,412 | 37.994603 | 37.991084 | 1,268 and two borders |
| 1,413 | 37.994603 | 37.992851 | 1,340 and a border |
| 1,414 | 37.999453 | 37.993565 | 1,341 and a border |
| 1,488 | 38.994603 | 38.992851 | 1,340 and two borders |
| 1,489 | 38.996809 | 38.993565 | 1,341 and two borders |
| 1,490 | 38.996809 | 38.994978 | 1,415 and a border |
| 1,491 | 38.996809 | 38.995009 | 1,416 and a border |
| 1,567 | 39.996809 | 39.994978 | 1,415 and two borders |
| 1,568 | 39.996809 | 39.995009 | 1,416 and two borders |
| 1,569 | 39.999316 | 39.996364 | 1,492 and a border |
| 1,570 | 39.999316 | 39.998482 | 1,571 |

All nine certificates pass the checker above and the independent one of the Squares Project. There is no Lean proof of them, and nobody outside the
project has checked them. They are upper bounds: shorter packings may exist.

```sh
for n in 1130 1198 1268 1340 1341 1415 1416 1492 1571; do PYTHONPATH=src python3 -m verify n$n/n$n.cert.json; done
python3 -I scripts/witness.py n1130/n1130.cert.json      # writes n1130/n1130_witness.yaml, for the independent checker
```

**How they were made.** A pinwheel has a tilted core and four arms that run to the walls between upright squares. We took Joost de Winter's pinwheel of 1,000
squares, made its arms 9 squares wide instead of 8, lengthened them by whole strips, and then searched for less overlap in a box slightly smaller than the grid's.

**What "before" means.** The best side we found on 26 and 27 December 2026 in these sources: the lists of [Couzo](https://github.com/franciscouzo/square-packing) (commit `712c6a6`) and
[Polkovskyi](https://github.com/Mishapolk/square-packing-records) (`b637e6c`), the comparison in
[de Winter's repository](https://github.com/JoostdeWinter/square-packing/tree/main/above1000/comparisons) (`d195a28`), and
[Hosono's packings](https://github.com/wand125/square-packing/tree/main/problems/square-deficiency/small) (`e2c24ca`), which hold one count for each side from 15 to 1,000. Hosono's sides
are quoted from that table. We have not checked those packings ourselves. For 1,130, 1,198, 1,341,
1,416, 1,492 and 1,571 squares these give nothing below the grid. The Squares Project's table stops at 324 and Kaggle's at 1,000, so a claim made elsewhere could still have been missed.

## General theorems in Lean

[`lean-general`](lean-general/README.md) has theorems about squares near a full `k` by `k` grid, for every `k`, proved in Lean 4 with its three standard axioms. Three examples:

- Let `m` be the least whole number with `k <= m^2 + m + 1`. Squares with small tilts save a length in proportion to the tilt exactly when at least `k + m` cells of the grid are empty.
- With one more empty cell than `k`, tilts up to a small `e` can shorten the side by `k e^2/27`, and never by more than `8(k - 1) e^2` (for `k >= 4`).
- If `k^2 - k` squares fit in side `k - d` with `d > 0`, at any tilts, then at least `5.8 (k - 1) d` of them are tilted.

They solve no open case and give no record packing. Much of this builds on ideas of Joost de Winter, Hakan Karakuş and Evan Daniel. The page says for each group what was known before and what we did not find elsewhere.
Nobody outside the project has reviewed the statements.

## 41 and 42 squares

The argument is in [`PROOF.md`](src/marks/PROOF.md). In short: 45 marks are placed so that every unit square in the container
contains one. Each packed square owns the mark nearest its centre, so with 42 squares exactly three marks are unused, and with
41 exactly four. That gives 3,611 and 37,526 cases up to reflection. In each case a search shows that the squares cannot all
be placed.

At side 6.95, for 42 squares:

| Program | Arithmetic | Cases closed | Work |
| --- | --- | --- | --- |
| First, [`look42.cc`](check43/look42.cc) (C++) | Integers, rounded outwards | 3,611 of 3,611 | 334,505 steps, 10.6 CPU-hours |
| Second, [`finer_marks.py`](scripts/finer_marks.py) (Python with Numba) | Floating point with a safety margin | 3,611 of 3,611 | 202,476 steps, 20.9 CPU-hours |

`look42.cc` is `check43.cc` with another choice of splits: it tries up to 20 and takes the one whose two halves shrink most. The rules that remove
placements are the same. The file also holds a rule for side 7, which is switched off here.

The bound for 41, and the earlier bound of 6.94 for 42:

| Program | Arithmetic | 42 at 6.94 | 41 at 6.90 |
| --- | --- | --- | --- |
| First, [`check43`](check43) (C++, adapted from Joost de Winter's code) | Integers, rounded outwards | 3,611 of 3,611, 26 CPU-hours | 37,526 of 37,526, 58 CPU-hours |
| Second, [`src/marks`](src/marks) (Python with Numba) | Floating point with a safety margin | 3,611 of 3,611, 35 CPU-hours | 37,526 of 37,526, 90 CPU-hours |

The tables in [`results`](results) have a row for each case. They record outcomes and are not proofs that can be checked by themselves:
to check a case, run it again.

**What the two programs share.** No code, but the same marks, the same way of forming cases and the same two rules (two squares must
not overlap, and seven separate squares cannot each cut a length of 1 from one line shorter than 7). An error in that argument would
affect both. The author of the second program had read the first.

### In Lean, for 42 at side 6.94

[`lean-42`](lean-42/README.md) proves that 42 unit squares do not fit in side 6.94. It uses the same argument with its own checker, whose correctness is proved in Lean. All 3,611 cases are accepted.
The computations use `native_decide`, so Lean's compiler is trusted as well as its kernel. The bound of 6.95 is not proved in Lean.

### Check it

```sh
python3 -I results/check_tables.py       # every case is in the tables once, for both programs
python3 -I check43/cover43.py            # every unit square in side 7 contains a mark (exact)
```

For 42 at side 6.95, on Linux with g++, after `pip install -r requirements.txt` for the second program:

```sh
g++ -O3 -march=native -std=c++20 -DBINS=128 -DSIDE=6950000 check43/look42.cc -o look42
LOOK=20 python3 -I check43/run.py 42 ./look42 log42-6.95.txt 0 3611 8
python3 scripts/finer_marks.py 6.95 --squares 42 --cases 0-3610 --bins 96 --tries 40 --jobs 8 --out second42-6.95.csv
```

For the other results, first program. Most cases close with 64 angle bins. The second build does those that do not:

```sh
cd check43
for b in 64 128; do g++ -O3 -march=native -std=c++17 -DSIDE=6940000 -DBINS=$b check43.cc -o c42-$b; done
python3 -I run.py 42 ./c42-64 log42.txt 0 3611 8
python3 -I run.py 42 ./c42-128 log42.txt 0 3611 8
```

For 41, use `-DSIDE=6900000`, `run.py 41` and the range `0 37526`.

Second program, after `pip install -r requirements.txt`:

```sh
PYTHONPATH=src python3 -m marks 6.94 --squares 42 --nodes 200000 --jobs 8 --out second42.csv
python3 scripts/finer_marks.py 6.9 --squares 41 --cases 0-37525 --bins 96 --jobs 8 --out second41.csv
```

A shorter range of cases gives a quick sample. All of these can be stopped and started again.

Control: real packings must survive the search. With a checkout of jlevy/squares,
`python3 -I check43/controls43.py PATH --side 6940000` places the known packings of 37 to 41 squares at random and checks that none is refuted.

### Not done

- No review from outside. No formal proof of 6.95 for 42 or of 6.90 for 41.
- The second program rests on a rounding argument, not on exact arithmetic.
- The compilers and the computers are trusted.

## Credit

- **72:** made by shrinking the packing of 90 squares by [Joost de Winter](https://github.com/JoostdeWinter/square-packing/tree/main/n90)
  (MIT licence, copyright 2026 Joost de Winter). That packing improves one by jazivxt (T-303), which was built from a crop of
  de Winter's packing of 157.
- **1,130 to 1,571:** the design is Joost de Winter's. All nine were made from his
  [packing of 1,000 squares](https://github.com/JoostdeWinter/square-packing/tree/main/pinwheels_dec16) (MIT licence, copyright 2026 Joost de Winter; made with
  GPT-6.3 Astra). He credits the pinwheel design to Guilherme Dias da Fonseca and Samanyu-dev (109 squares, November 2026) and to Evan Daniel's pinwheels,
  and some of his starting positions to [Evan Daniel's atlas](https://evand.github.io/square-packing/frontier.html) (MIT licence).
- **General theorems:** see the [credits there](lean-general/README.md).
- **41 and 42:** the line search and the code that `check43` is adapted from are Joost de Winter's
  ([issue 1330](https://github.com/jlevy/squares/issues/1330)). The marks follow Wolfram Bentz, the unused marks and lines are wlo2's,
  and the overlap rule is Mira Cult's. Yubin Kim used 45 marks with three and four unused for 42 and 41 before us.

The programs, the searches and this text were made by Claude Opus 5.6 (Anthropic) in a project of Ender Bailey.

Licence: [MIT](LICENSE). Parts adapted from Joost de Winter's work: [MIT](LICENSE.de-Winter). Evan Daniel's notice: [MIT](LICENSE.Evan-Daniel).
Parts of `lean-42` and `lean-general` adapted from Michael Lingzhi Li's work: [MIT](LICENSE.Li).
