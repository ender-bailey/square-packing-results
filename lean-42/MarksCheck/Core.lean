/-
A checker for the marks method with lines: does a proof tree close one class of packings?

Built on the data types, exact polygon cuts and angle grid of Michael Li's `SqCheck`
(github.com/MichaelLLi/packing-26-unit-squares, MIT). New here: polygons with small integer
corners and an error radius, one pass of the pair rule over all angle bins, and lines.

No Mathlib. Everything marked "untrusted" only proposes cuts; a wrong proposal is not applied.
Soundness is proved in `Marks/`.
-/
import SqCheck.Core

namespace Marks

open SqCheck

/-- Coordinates are natural numbers in units of `1 / S`. -/
def S : Nat := 16777216

/-- All coordinates are below `H` (that is, 16). -/
def H : Nat := 268435456

structure P where
  x : Nat
  y : Nat
deriving Inhabited, Repr

@[inline] def P.pt (p : P) : Pt := ⟨p.x, p.y, S⟩

/-- The centre of the square is within `r / S` (in each coordinate) of the hull of `pts`. -/
structure Cell where
  pts : List P
  r : Nat
deriving Inhabited

abbrev Tile := Array Cell      -- one cell per angle bin
abbrev State := Array Tile

def noCell : Cell := ⟨[], 0⟩

@[inline] def Cell.isEmpty (c : Cell) : Bool := c.pts.isEmpty

/-- `f` holds for all numbers below `n`. -/
@[specialize] def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

/-- Largest value of `f` below `n`. -/
@[specialize] def maxBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.max (f n) (maxBelow f n)

/-! ### Directions

Direction `4 k + q` is end direction `k` of the grid after `q` quarter turns. Its components
have the signs `(+, +), (-, +), (-, -), (+, -)` for `q = 0, 1, 2, 3`. -/

structure Dir where
  ax : Nat      -- |x|
  ay : Nat      -- |y|
  R : Nat       -- length
  q : Nat
deriving Inhabited

/-- `n . p` in units of `1 / S`, plus `H` times the size of each negative component. -/
@[inline] def Dir.dot (d : Dir) (p : P) : Nat :=
  match d.q with
  | 0 => d.ax * p.x + d.ay * p.y
  | 1 => d.ax * (H - p.x) + d.ay * p.y
  | 2 => d.ax * (H - p.x) + d.ay * (H - p.y)
  | _ => d.ax * p.x + d.ay * (H - p.y)

/-- The direction with its signs. -/
def Dir.vec (d : Dir) : Int × Int :=
  match d.q with
  | 0 => (d.ax, d.ay)
  | 1 => (-d.ax, d.ay)
  | 2 => (-d.ax, -d.ay)
  | _ => (d.ax, -d.ay)

def mkDir (geo : Geo) (n : Nat) : Dir :=
  let u := geo.U.getD (n / 4) (1, 0)
  let c := u.1.toNat
  let s := u.2.toNat
  let q := n % 4
  ⟨if q % 2 == 0 then c else s, if q % 2 == 0 then s else c, (geo.R.getD (n / 4) 1).toNat, q⟩

deriving instance Inhabited for SqCheck.Geo

@[inline] def nl (i : Nat) : Float := i.toUInt64.toFloat
@[inline] def fl (i : Int) : Float := i.toInt64.toFloat

def floats (dirs : Array Dir) (f : Dir → Float) : FloatArray := ⟨dirs.map f⟩

/-- Limits are widened by the error radius `usual`, as long as the cell's is not larger. -/
def usual : Nat := 200

def backOf (d : Dir) : Float :=
  let v := d.vec
  nl ((d.ax + d.ay) * (usual + 1)) + 2 * nl d.R
    - nl ((if v.1 < 0 then d.ax * H else 0) + (if v.2 < 0 then d.ay * H else 0))

structure Env where
  L : Frac
  seats : Nat                     -- so many long chords do not fit on a line
  rho : Frac
  marks : Array Pt
  geo : Geo
  dirs : Array Dir                -- 4 (K + 1) of them
  kap : Array Nat                 -- per bin: (p + q) kap / S <= 1/2 when p d + q e is a unit vector
                                  -- and d, e are the ends of the bin
  sup : Array (Array Nat)         -- [bin][direction]: least half width of a square of the bin
  dep : Array Nat                 -- per bin: lines this close to the centre cut a long chord
  fx : FloatArray                 -- per direction, for proposing cuts only: the components,
  fy : FloatArray
  fb : FloatArray                 -- and what turns a limit into a bound on `x p.x + y p.y`
deriving Inhabited

def Env.dir (e : Env) (n : Nat) : Dir := e.dirs.getD n default

/-- `kap` is small enough for bin `a`: `8 kap^2 <= S^2 (1 + cos width)`. -/
def kapOk (geo : Geo) (a k : Nat) : Bool :=
  let u := geo.U.getD a (1, 0)
  let v := geo.U.getD (a + 1) (1, 0)
  let w := geo.R.getD a 1 * geo.R.getD (a + 1) 1
  decide (0 < k) &&
    decide (8 * ((k : Int) * k) * w ≤ (S : Int) * S * (w + (u.1 * v.1 + u.2 * v.2)))

/-- The largest number found by bisection that passes `ok`, or `lo`. -/
def bisect (ok : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n + 1, lo, hi =>
    let m := (lo + hi) / 2
    if ok m then bisect ok n m hi else bisect ok n lo m

/-! ### Half widths

The half width of a square with side directions `u, v` along `d` is `(|d.u| + |d.v|) / 2`. If no
sign changes between the ends of the two bins, it is bilinear there, and the values at the ends
bound it from below. -/

@[inline] def idot (u v : Int × Int) : Int := u.1 * v.1 + u.2 * v.2

/-- Twice the half width along `d` of the square with grid direction `u`, not divided by lengths. -/
def wide (d u : Int × Int) : Nat := (idot d u).natAbs + (idot d (rot 1 u)).natAbs

/-- Half width along direction `n`, at the ends of bin `a`, in units `1 / (S R_n)`, rounded down. -/
def supOf (geo : Geo) (kap : Nat) (a : Nat) (n : Nat) (d : Dir) : Nat :=
  if n / 4 == a || n / 4 == a + 1 then kap * d.R
  else
    let f (k : Nat) := (S * wide d.vec (geo.U.getD k (1, 0))) / (2 * (geo.R.getD k 1).toNat)
    Nat.min (f a) (f (a + 1))

def sameSign (a b c d : Int) : Bool :=
  (decide (0 ≤ a) && decide (0 ≤ b) && decide (0 ≤ c) && decide (0 ≤ d))
    || (decide (a ≤ 0) && decide (b ≤ 0) && decide (c ≤ 0) && decide (d ≤ 0))

/-- Between directions `4 b + q` and `4 (b + 1) + q` no side direction of bin `a` is crossed. -/
def aligned (geo : Geo) (a b : Nat) : Bool :=
  a == b ||
    let u := geo.U.getD a (1, 0)
    let v := geo.U.getD (a + 1) (1, 0)
    let d := geo.U.getD b (1, 0)
    let e := geo.U.getD (b + 1) (1, 0)
    sameSign (idot d u) (idot d v) (idot e u) (idot e v)
      && sameSign (idot d (rot 1 u)) (idot d (rot 1 v)) (idot e (rot 1 u)) (idot e (rot 1 v))

/-! ### Lines

A unit square at angle `t` cuts at least `l` from every axis-parallel line within
`(c + s)/2 - l c s` of its centre, if `l <= 1`. With `u = c + s` this is `(u - l (u^2 - 1)) / 2`,
which falls as `u` grows, and `u <= m S / (2 kap)` for the larger value `m` of `u` at the ends of
the bin. -/

def depOk (geo : Geo) (kap len a D : Nat) : Bool :=
  [a, a + 1].all fun k =>
    let u := geo.U.getD k (1, 0)
    -- `u <= n / d`
    let n : Int := (u.1 + u.2) * S
    let d : Int := 2 * kap * geo.R.getD k 1
    decide (0 < d) && decide (d ≤ n) &&
      -- 2 D / S < u - l (u^2 - 1)
      decide (2 * (D : Int) * (d * d) < S * (n * d) - len * (n * n - d * d))

/-! ### Building the environment -/

/-- Round a point down to the lattice. -/
def rnd (p : Pt) : P := ⟨((p.x * S) / p.d).toNat, ((p.y * S) / p.d).toNat⟩

def nonneg (ps : List Pt) : Bool := ps.all fun p => decide (0 < p.d) && decide (0 ≤ p.x) && decide (0 ≤ p.y)

/-- `m` chords longer than `len / S` do not fit in length `L`. -/
def chordLen (L : Frac) (m : Nat) : Nat := ((L.n * S) / (m * L.d)).toNat + 1

structure Setup where
  L : Frac
  seats : Nat
  rho : Frac
  marks : List (Frac × Frac)
  grid : List (Int × Int)

def mkEnv (s : Setup) : Option Env :=
  if !(s.seats > 0 && s.rho.d > 0 && s.rho.n > 0 && s.L.d > 0 && s.L.n > 0) then none
  else if !(s.marks.all fun m => m.1.d > 0 && m.2.d > 0) then none
  else match mkGeo s.grid with
    | .error _ => none
    | .ok geo =>
      let N := 4 * (geo.K + 1)
      let dirs := (Array.range N).map (mkDir geo)
      let kap := (Array.range geo.K).map fun a => bisect (kapOk geo a) 27 1 (S / 2 + 1)
      let len := chordLen s.L s.seats
      let dep := (Array.range geo.K).map fun a =>
        bisect (depOk geo (kap.getD a 0) len a) 27 0 (S / 2 + 1)
      let good := decide (len ≤ S) && decide (S ≤ 2 * len) && decide (s.L.n ≤ s.seats * s.L.d) && allBelow (fun a =>
        kapOk geo a (kap.getD a 0) && depOk geo (kap.getD a 0) len a (dep.getD a 0)
          && allBelow (aligned geo a) geo.K && nonneg (wallBox s.L geo a)) geo.K
      if !good then none
      else some {
        L := s.L, seats := s.seats, rho := s.rho, marks := (s.marks.map markPt).toArray, geo := geo, dirs := dirs,
        kap := kap, dep := dep,
        fx := floats dirs fun d => fl d.vec.1, fy := floats dirs fun d => fl d.vec.2,
        fb := floats dirs backOf,
        sup := (Array.range geo.K).map fun a =>
          dirs.mapIdx fun n d => supOf geo (kap.getD a 0) a n d }

/-! ### Cuts -/

/-- The line `d . p = c` (`d.R` is not used). -/
structure Line where
  d : Dir
  c : Nat
deriving Inhabited

/-- `x <= v` and `x >= v`, or the same for `y`. -/
def below (ax v : Nat) : Line := ⟨if ax == 0 then ⟨1, 0, 0, 0⟩ else ⟨0, 1, 0, 0⟩, v⟩
def above (ax v : Nat) : Line := ⟨if ax == 0 then ⟨1, 0, 0, 2⟩ else ⟨0, 1, 0, 2⟩, H - v⟩

/-- `x >= v - D` -/
def aboveLess (ax v D : Nat) : Line := ⟨(above ax v).d, H + D - v⟩

/-- `p + (q - p) u / w`, to within 1. -/
@[inline] def between (p q u w : Nat) : Nat :=
  if p ≤ q then p + (q - p) * u / w else p - (p - q) * u / w

/-- The two outermost points where the line meets segments between `lo` and `hi` corners, rounded.
Along the line `x` and `y` grow together, or one grows as the other falls; so the outermost
points have the extreme values of both. Each corner comes with its distance from the line. -/
def ends (l : Line) (lo hi : List (Nat × P)) : List P :=
  let zs := lo.flatMap fun (u, p) => hi.map fun (v, q) =>
    (⟨between p.x q.x u (u + v), between p.y q.y u (u + v)⟩ : P)
  match zs with
  | [] => []
  | z :: zs =>
    let x0 := zs.foldl (fun m z => Nat.min m z.x) z.x
    let x1 := zs.foldl (fun m z => Nat.max m z.x) z.x
    let y0 := zs.foldl (fun m z => Nat.min m z.y) z.y
    let y1 := zs.foldl (fun m z => Nat.max m z.y) z.y
    if l.d.q == 0 || l.d.q == 2 then [⟨x0, y1⟩, ⟨x1, y0⟩] else [⟨x0, y0⟩, ⟨x1, y1⟩]

/-- Corners of the two parts of the cell, `d . p <= c` and `d . p >= c`. -/
def split (l : Line) (ps : List P) : List P × List P :=
  let lo := ps.filterMap fun p => let v := l.d.dot p; if v < l.c then some (l.c - v, p) else none
  let hi := ps.filterMap fun p => let v := l.d.dot p; if l.c < v then some (v - l.c, p) else none
  let on := ps.filter fun p => l.d.dot p == l.c
  let new := on ++ ends l lo hi
  (lo.map (·.2) ++ new, hi.map (·.2) ++ new)

def inBox (ps : List P) : Bool := ps.all fun p => Nat.ble p.x H && Nat.ble p.y H

/-- The same lines, for removing `x >= v` and `x <= v`. -/
def above' (ax v : Nat) : Line := below ax v
def below' (ax v : Nat) : Line := above ax v

/-- Keep the part of the cell with `d . p <= c`. -/
def keep (c : Cell) (l : Line) : Cell :=
  -- the hull point can lie beyond the line by the error radius
  let l : Line := ⟨l.d, l.c + (l.d.ax + l.d.ay) * c.r⟩
  if c.pts.all (fun p => Nat.ble (l.d.dot p) l.c) || !inBox c.pts then c
  else ⟨(split l c.pts).1, c.r + 1⟩

/-- Remove the part with `d . p >= c` if `bad` confirms that all of it is impossible. -/
@[specialize] def cutIf (bad : Cell → Bool) (c : Cell) (l : Line) : Cell :=
  if c.pts.all (fun p => Nat.blt (l.d.dot p) l.c) || !inBox c.pts then c
  else
    let (lo, hi) := split l c.pts
    if bad ⟨hi, c.r + 1⟩ then ⟨if c.pts.all (fun p => Nat.ble l.c (l.d.dot p)) then [] else lo, c.r + 1⟩
    else c

/-! ### Proposing cuts (untrusted)

The half-planes `X[i] p.x + Y[i] p.y > L[i]`, in lattice units; their common part is to be
removed. -/

structure Half where
  x : Float
  y : Float
  lim : Float
deriving Inhabited

/-- The first half-plane from `i` on, going round, that does not hold the point; `N` if none. -/
@[specialize] def findOut (X Y L : FloatArray) (x y : Float) (N : Nat) : Nat → Nat → Nat
  | 0, _ => N
  | n + 1, i =>
    let i := if i < N then i else 0
    if X.get! i * x + Y.get! i * y ≤ L.get! i then i else findOut X Y L x y N n (i + 1)

/-- How far from `s` (inside) towards `e` one can go before leaving. -/
def exitAt (X Y L : FloatArray) (sx sy ex ey : Float) : Nat → Float → Float
  | 0, t => t
  | i + 1, t =>
    let v := X.get! i * ex + Y.get! i * ey - L.get! i
    if v ≤ 0 then
      let u := X.get! i * sx + Y.get! i * sy - L.get! i
      let w := u / (u - v)
      exitAt X Y L sx sy ex ey i (if w < t then w else t)
    else exitAt X Y L sx sy ex ey i t

/-- Lines that cut off what the common part of the half-planes takes from the corners `P`. -/
def proposeF (X Y L : FloatArray) (pts : List P) : List Line := Id.run do
  let N := L.size
  let raw := (pts.map fun p => (nl p.x, nl p.y)).toArray
  let n := raw.size
  if n == 0 then return []
  -- order around the middle
  let mut mx := 0.0
  let mut my := 0.0
  for p in raw do
    mx := mx + p.1
    my := my + p.2
  mx := mx / n.toFloat
  my := my / n.toFloat
  let P := if n < 3 then raw else
    ((raw.map fun p => (Float.atan2 (p.2 - my) (p.1 - mx), p)).insertionSort
      fun a b => a.1 < b.1).map (·.2)
  let mut ins : Array Bool := #[]
  let mut cnt := 0
  let mut last := 0
  for p in P do
    -- neighbours are mostly outside the same half-planes
    let f := findOut X Y L p.1 p.2 N N (if last < 12 then 0 else last - 12)
    let ok := f == N
    unless ok do last := f
    ins := ins.push ok
    if ok then cnt := cnt + 1
  if cnt == 0 then return []
  if cnt == n then return [⟨⟨0, 0, 0, 0⟩, 0⟩]
  let leave (s e : Float × Float) : Float × Float :=
    let t := exitAt X Y L s.1 s.2 e.1 e.2 N 1.0
    (s.1 + t * (e.1 - s.1), s.2 + t * (e.2 - s.2))
  let mut out := []
  for i in [0:n] do
    let prev := (i + n - 1) % n
    if ins[i]! && !ins[prev]! then
      let mut e := i
      for _ in [0:n] do
        if ins[(e + 1) % n]! then e := (e + 1) % n else break
      let A := leave P[i]! P[prev]!
      let B := leave P[e]! P[(e + 1) % n]!
      let mut dx := B.1 - A.1
      let mut dy := B.2 - A.2
      -- the normal points to the corners that go
      let mut nx := dy
      let mut ny := -dx
      if dx * dx + dy * dy < 25 then
        nx := P[i]!.1 - A.1
        ny := P[i]!.2 - A.2
      let len := Float.sqrt (nx * nx + ny * ny)
      if len > 0 then
        nx := nx / len
        ny := ny / len
        let mut far := nx * (P[i]!.1 - A.1) + ny * (P[i]!.2 - A.2)
        let mut j := i
        for _ in [0:n] do
          if j == e then break
          j := (j + 1) % n
          let v := nx * (P[j]!.1 - A.1) + ny * (P[j]!.2 - A.2)
          if v > far then far := v
        if far > 500 then
          let a := Float.round (Float.abs nx * 32768)
          let b := Float.round (Float.abs ny * 32768)
          let d : Dir := ⟨a.toUInt64.toNat, b.toUInt64.toNat, 0,
            if nx ≥ 0 then (if ny ≥ 0 then 0 else 3) else if ny ≥ 0 then 1 else 2⟩
          let h := nl H
          let f (p : Float × Float) :=
            a * (if nx ≥ 0 then p.1 else h - p.1) + b * (if ny ≥ 0 then p.2 else h - p.2)
          let c1 := f A
          let c2 := f B
          out := ⟨d, ((if c1 < c2 then c2 else c1) + 32768 * 150).toUInt64.toNat⟩ :: out
  return out

def propose (F : Array Half) (pts : List P) : List Line :=
  proposeF ⟨F.map (·.x)⟩ ⟨F.map (·.y)⟩ ⟨F.map (·.lim)⟩ pts

/-! ### The starting polygons -/

/-- The cell as a plain polygon that contains it. -/
def fat (c : Cell) : Poly :=
  c.pts.flatMap fun p =>
    [⟨p.x - c.r, p.y - c.r, S⟩, ⟨p.x + c.r, p.y - c.r, S⟩,
     ⟨p.x + c.r, p.y + c.r, S⟩, ⟨p.x - c.r, p.y + c.r, S⟩]

/-- Every centre in the cell is too far from the mark `m`. -/
def badCore (e : Env) (a : Nat) (m : Pt) (q : Nat) (c : Cell) : Bool :=
  let X := fat c
  coreOk (e.geo.U.getD a (1, 0)) (e.geo.R.getD a 1) e.rho m q X
    && coreOk (e.geo.U.getD (a + 1) (1, 0)) (e.geo.R.getD (a + 1) 1) e.rho m q X

/-- Every centre in the cell is nearer to the mark `z` than to `m`. -/
def badNear (e : Env) (a : Nat) (m z : Pt) (q : Nat) (c : Cell) : Bool :=
  let X := fat c
  nearOk (e.geo.U.getD a (1, 0)) m z q X && nearOk (e.geo.U.getD (a + 1) (1, 0)) m z q X

def coreHalves (e : Env) (a : Nat) (m : Pt) (q : Nat) : Array Half :=
  #[a, a + 1].map fun k =>
    let u := rot q (e.geo.U.getD k (1, 0))
    let R := fl (e.geo.R.getD k 1)
    let x := fl u.1 / R
    let y := fl u.2 / R
    let s := nl S
    ⟨-x, -y, s * (fl e.rho.n / fl e.rho.d - (x * (fl m.x / fl m.d) + y * (fl m.y / fl m.d))) + 20⟩

def nearHalves (e : Env) (a : Nat) (m z : Pt) (q : Nat) : Array Half :=
  #[a, a + 1].flatMap fun k =>
    let u := rot q (e.geo.U.getD k (1, 0))
    let R := fl (e.geo.R.getD k 1)
    let s := nl S
    #[0, 1, 2, 3].map fun t =>
      let g := rot t u
      let ux := fl u.1 / R
      let uy := fl u.2 / R
      let gx := fl g.1 / R
      let gy := fl g.2 / R
      ⟨gx - ux, gy - uy, s * (gx * (fl z.x / fl z.d) + gy * (fl z.y / fl z.d)
        - ux * (fl m.x / fl m.d) - uy * (fl m.y / fl m.d)) + 20⟩

def closeTo (m z : Pt) : Bool :=
  let x := fl m.x / fl m.d - fl z.x / fl z.d
  let y := fl m.y / fl m.d - fl z.y / fl z.d
  0 < x * x + y * y && x * x + y * y < 3.6

/-- All centres in bin `a` of a square that owns mark `i`. -/
def firstCell (e : Env) (i a : Nat) : Cell :=
  let m := e.marks.getD i default
  let c0 : Cell := ⟨(wallBox e.L e.geo a).map rnd, 1⟩
  let near := (List.range e.marks.size).filter fun j =>
    j != i && closeTo m (e.marks.getD j default)
  let step (c : Cell) : Cell :=
    let c := (List.range 4).foldl (fun c q =>
      (propose (coreHalves e a m q) c.pts).foldl (cutIf (badCore e a m q)) c) c
    near.foldl (fun c j => (List.range 4).foldl (fun c q =>
      let z := e.marks.getD j default
      (propose (nearHalves e a m z q) c.pts).foldl (cutIf (badNear e a m z q)) c) c) c
  step (step (step c0))

def firstState (e : Env) : State :=
  (Array.range e.marks.size).map fun i => (Array.range e.geo.K).map fun a => firstCell e i a

/-! ### The pair rule -/

/-- Largest `d . p` over the corners, in machine words. -/
def Dir.topW (d : Dir) (p : P) (ps : List P) : Nat :=
  let a := d.ax.toUInt64
  let b := d.ay.toUInt64
  let h : UInt64 := 268435456
  (match d.q with
  | 0 => ps.foldl (fun (m : UInt64) (p : P) => max m (a * p.x.toUInt64 + b * p.y.toUInt64))
      (a * p.x.toUInt64 + b * p.y.toUInt64)
  | 1 => ps.foldl (fun (m : UInt64) (p : P) => max m (a * (h - p.x.toUInt64) + b * p.y.toUInt64))
      (a * (h - p.x.toUInt64) + b * p.y.toUInt64)
  | 2 => ps.foldl (fun (m : UInt64) (p : P) => max m (a * (h - p.x.toUInt64) + b * (h - p.y.toUInt64)))
      (a * (h - p.x.toUInt64) + b * (h - p.y.toUInt64))
  | _ => ps.foldl (fun (m : UInt64) (p : P) => max m (a * p.x.toUInt64 + b * (h - p.y.toUInt64)))
      (a * p.x.toUInt64 + b * (h - p.y.toUInt64))).toNat

/-- The same in natural numbers, for when machine words could overflow. -/
@[noinline] def Dir.topN (d : Dir) (p : P) (ps : List P) : Nat :=
  ps.foldl (fun m p => Nat.max m (d.dot p)) (d.dot p)

def Dir.top (d : Dir) (small : Bool) (p : P) (ps : List P) : Nat :=
  if small && Nat.blt d.ax 1073741824 && Nat.blt d.ay 1073741824 then d.topW p ps else d.topN p ps

/-- Reach of the cell in every direction, with its error radius; empty for an empty cell. -/
def reaches (e : Env) (c : Cell) : Array Nat :=
  match c.pts with
  | [] => #[]
  | p :: ps =>
    let small := inBox (p :: ps)
    e.dirs.map fun d =>
      d.top small p ps + (d.ax + d.ay) * c.r

/-- Largest `reach - half width` over the first bins of the source. -/
def phiUpTo (e : Env) (M : Array (Array Nat)) : Nat → Array Nat
  | 0 => Array.replicate e.dirs.size 0
  | b + 1 =>
    let mb := M.getD b #[]
    if mb.isEmpty then phiUpTo e M b
    else Array.zipWith (fun m v => Nat.max m v) (phiUpTo e M b)
      (Array.zipWith (fun r s => r - s) mb (e.sup.getD b #[]))

def phiOf (e : Env) (M : Array (Array Nat)) : Array Nat := phiUpTo e M e.geo.K

/-- What bin `b` of the source asks in its own direction `n`, before the target's half width. -/
@[inline] def ownLim (e : Env) (M : Array (Array Nat)) (b n : Nat) : Nat :=
  let mb := M.getD b #[]
  if mb.isEmpty then 0
  else mb.getD n 0 - e.kap.getD b 0 * (e.dir n).R

/-- The larger of the two bins that have direction `n` as an end. -/
def ownOf (e : Env) (M : Array (Array Nat)) : Array Nat :=
  (Array.range e.dirs.size).map fun n =>
    let k := n / 4
    let v := if k < e.geo.K then ownLim e M k n else 0
    if 0 < k then Nat.max v (ownLim e M (k - 1) n) else v

/-- A target centre `w` of bin `a` with `n . w > limits[n]` for all `n` overlaps every pose of
the source. -/
def limits (e : Env) (own phi : Array Nat) (a : Nat) : Array Nat :=
  let ka := e.kap.getD a 0
  (List.range 8).foldl (fun l i =>
    let n := 4 * a + i
    l.modify n fun v => Nat.max v (phi.getD n 0 - ka * (e.dir n).R))
    (Array.zipWith (fun v s => v - s) own (e.sup.getD a #[]))

def beats (e : Env) (lim : Array Nat) (r : Nat) (p : P) : Bool :=
  allBelow (fun n => let d := e.dir n; Nat.blt (lim.getD n 0 + (d.ax + d.ay) * r) (d.dot p))
    e.dirs.size

/-- Every centre in the cell overlaps every pose of the source. -/
def badPair (e : Env) (lim : Array Nat) (c : Cell) : Bool :=
  c.pts.all fun p => Nat.ble p.x H && Nat.ble p.y H && beats e lim c.r p

/-- Lower bounds on `x`, `y`, `H - x` and `H - y` over a cell. -/
structure Box where
  x0 : Nat
  y0 : Nat
  x1 : Nat
  y1 : Nat

@[inline] def Dir.low (d : Dir) (b : Box) : Nat :=
  match d.q with
  | 0 => d.ax * b.x0 + d.ay * b.y0
  | 1 => d.ax * b.x1 + d.ay * b.y0
  | 2 => d.ax * b.x1 + d.ay * b.y1
  | _ => d.ax * b.x0 + d.ay * b.y1

def leastOf (f : P → Nat) (p : P) (ps : List P) : Nat := ps.foldl (fun m p => Nat.min m (f p)) (f p)

/-- `badPair`, but a direction is tried on a box around the cell first. -/
def badPairF (e : Env) (lim : Array Nat) (c : Cell) : Bool :=
  match c.pts with
  | [] => true
  | p :: ps =>
    let x0 := leastOf (·.x) p ps
    let y0 := leastOf (·.y) p ps
    let x1 := leastOf (fun p => H - p.x) p ps
    let y1 := leastOf (fun p => H - p.y) p ps
    let r := c.r
    Nat.ble r x0 && Nat.ble r y0 && Nat.ble r x1 && Nat.ble r y1 && inBox c.pts &&
      let b : Box := ⟨x0 - r, y0 - r, x1 - r, y1 - r⟩
      allBelow (fun n =>
        let d := e.dir n
        let l := lim.getD n 0
        Nat.blt l (d.low b) || c.pts.all fun p => Nat.blt (l + (d.ax + d.ay) * r) (d.dot p))
        e.dirs.size

/-- Limits, and the same as half-planes for cells of radius up to `usual`. -/
structure Ask where
  lim : Array Nat
  half : FloatArray
deriving Inhabited

def halvesFrom (e : Env) (lim : Array Nat) (more : Nat) : Nat → Nat → FloatArray → FloatArray
  | 0, _, out => out
  | k + 1, n, out =>
    let v := nl (lim.getD n 0) + e.fb.get! n
    halvesFrom e lim more k (n + 1)
      (out.push (if more == 0 then v else let d := e.dir n; v + nl ((d.ax + d.ay) * more)))

def halves (e : Env) (lim : Array Nat) (r : Nat) : FloatArray :=
  halvesFrom e lim (r - usual) lim.size 0 (.emptyWithCapacity lim.size)

/-- A box around the corners `ps`, in floating point: the ends of `x`, then of `y`. -/
def spanF : List P → Float → Float → Float → Float → Float × Float × Float × Float
  | [], a, b, c, d => (a, b, c, d)
  | p :: ps, a, b, c, d =>
    let x := nl p.x
    let y := nl p.y
    spanF ps (if x < a then x else a) (if b < x then x else b) (if y < c then y else c)
      (if d < y then y else d)

/-- The directions whose half-plane does not hold the whole box: only they can matter. `none`:
one of them has the whole box outside, so there is nothing to cut. The box is `mx ± wx`, `my ± wy`. -/
def matter (X Y L : FloatArray) (mx my wx wy : Float) :
    Nat → FloatArray → FloatArray → FloatArray → Option (FloatArray × FloatArray × FloatArray)
  | 0, A, B, C => some (A, B, C)
  | i + 1, A, B, C =>
    let x := X.get! i
    let y := Y.get! i
    let l := L.get! i
    let v := x * mx + y * my - l
    let w := Float.abs x * wx + Float.abs y * wy
    if v > w then matter X Y L mx my wx wy i A B C
    else if v ≤ -w then none
    else matter X Y L mx my wx wy i (A.push x) (B.push y) (C.push l)

def pairCell (e : Env) (ask : Thunk Ask) (c : Cell) : Cell :=
  if c.pts.isEmpty then c
  else
    let a := ask.get
    let h := if c.r ≤ usual then a.half else halves e a.lim c.r
    let (x0, x1, y0, y1) := spanF c.pts 1e18 (-1e18) 1e18 (-1e18)
    match matter e.fx e.fy h ((x0 + x1) / 2) ((y0 + y1) / 2) ((x1 - x0) / 2) ((y1 - y0) / 2)
        h.size .empty .empty .empty with
    | none => c
    | some (X, Y, L) => (proposeF X Y L c.pts).foldl (cutIf (badPairF e a.lim)) c

/-- Remove from the tiles `is` what overlaps every pose of tile `j`. -/
def pairStep (e : Env) (st : State) (j : Nat) (is : List Nat) : State :=
  let M := (st.getD j #[]).map (reaches e)
  let phi := phiOf e M
  let own := ownOf e M
  let lims := (Array.range e.geo.K).map fun a => Thunk.mk fun _ =>
    let l := limits e own phi a
    (⟨l, halves e l 0⟩ : Ask)
  is.foldl (fun st i =>
    if i == j then st
    else st.modify i fun t => t.mapIdx fun a c => pairCell e (lims.getD a (Thunk.pure ⟨#[], .empty⟩)) c) st

/-! ### Lines -/

@[inline] def coord (ax : Nat) (p : P) : Nat := if ax == 0 then p.x else p.y

/-- Every pose of the tile cuts a long chord from the line at `v`. -/
def central (e : Env) (t : Tile) (ax : Nat) (v : Nat) : Bool :=
  allBelow (fun a =>
    let c := t.getD a noCell
    let D := e.dep.getD a 0
    c.pts.all fun p => let x := coord ax p; Nat.ble (x + c.r) (v + D) && Nat.ble (v + c.r) (x + D))
    e.geo.K

/-- Room left between a branch at a line and the test `central`. -/
def slack : Nat := 1024

/-- Branch at the line `v`: the tile is below it, above it, or cuts it well. -/
def part (e : Env) (t : Tile) (ax : Nat) (v : Nat) (which : Nat) : Tile :=
  t.mapIdx fun a c =>
    let D := e.dep.getD a 0 - slack
    if which == 0 then keep c (below ax (v - D))
    else if which == 1 then keep c (above ax (v + D))
    else keep (keep c (below ax (v + D))) (aboveLess ax v D)

def halve (t : Tile) (ax : Nat) (v : Nat) (which : Nat) : Tile :=
  t.map fun c => if which == 0 then keep c (below ax v) else keep c (above ax v)

/-- Every centre in the cell cuts a long chord from some line between `v1` and `v2`. -/
def badLine (e : Env) (a ax : Nat) (v1 v2 : Nat) (c : Cell) : Bool :=
  let D := e.dep.getD a 0
  c.pts.all fun p =>
    let x := coord ax p
    Nat.ble (v1 + c.r) (x + D) && Nat.ble (x + c.r) (v2 + D)

def cropCell (e : Env) (ax : Nat) (v1 v2 : Nat) (a : Nat) (c : Cell) : Cell :=
  let D := e.dep.getD a 0 - slack
  if c.isEmpty then c else
  -- the piece between `v1 - D` and `v2 + D` goes, if nothing is left on one side of it
  let bad := badLine e a ax v1 v2
  cutIf bad (cutIf bad c (above' ax (v1 - D))) (below' ax (v2 + D))

/-! ### Proof trees -/

inductive Op where
  | pair (j : Nat) (is : List Nat)
  | crop (ax : Nat) (v1 v2 : Nat) (six js : List Nat)   -- `seats - 1` tiles use up the line
  | part (i ax : Nat) (v : Nat)                         -- three children
  | halve (i ax : Nat) (v : Nat)                        -- two children
  | dead (i : Nat)                                      -- no pose left
  | full (ax : Nat) (v : Nat) (seven : List Nat)        -- `seats` long chords
deriving Repr, Inhabited

def distinct : List Nat → Bool
  | [] => true
  | p :: ps => !(ps.contains p) && distinct ps

/-- `ts` are `n` different tiles in play that all cut long chords from the line. -/
def crowd (e : Env) (on : Array Bool) (st : State) (n ax : Nat) (v : Nat) (ts : List Nat) : Bool :=
  ts.length == n && distinct ts && ts.all fun i => on.getD i false && central e (st.getD i #[]) ax v

def cropStep (e : Env) (on : Array Bool) (st : State) (ax : Nat) (v1 v2 : Nat)
    (six js : List Nat) : State :=
  if Nat.ble v1 v2 && crowd e on st (e.seats - 1) ax v1 six && crowd e on st (e.seats - 1) ax v2 six then
    js.foldl (fun st j => if six.contains j then st
      else st.modify j fun t => t.mapIdx fun a c => cropCell e ax v1 v2 a c) st
  else st

def isDead (t : Tile) : Bool := t.all (·.pts.isEmpty)

/-- Consume one subtree. `none`: rejected. -/
def run (e : Env) (on : Array Bool) : Nat → State → List Op → Option (List Op)
  | 0, _, _ => none
  | fuel + 1, st, ops =>
    match ops with
    | [] => none
    | .pair j is :: rest =>
      if on.getD j false then run e on fuel (pairStep e st j is) rest else none
    | .crop ax v1 v2 six js :: rest => run e on fuel (cropStep e on st ax v1 v2 six js) rest
    | .dead i :: rest =>
      if on.getD i false && isDead (st.getD i #[]) then some rest else none
    | .full ax v seven :: rest => if crowd e on st e.seats ax v seven then some rest else none
    | .part i ax v :: rest =>
      match run e on fuel (st.modify i fun t => part e t ax v 0) rest with
      | none => none
      | some rest =>
        match run e on fuel (st.modify i fun t => part e t ax v 1) rest with
        | none => none
        | some rest => run e on fuel (st.modify i fun t => part e t ax v 2) rest
    | .halve i ax v :: rest =>
      match run e on fuel (st.modify i fun t => halve t ax v 0) rest with
      | none => none
      | some rest => run e on fuel (st.modify i fun t => halve t ax v 1) rest

/-- The tiles in play when the marks in `unused` have no square. -/
def inPlay (n : Nat) (unused : List Nat) : Array Bool :=
  (Array.range n).map fun i => !(unused.contains i)

/-- The tree `ops` shows that no packing leaves exactly the marks `unused` without a square. -/
def closes (e : Env) (st : State) (unused : List Nat) (ops : List Op) : Bool :=
  run e (inPlay e.marks.size unused) (ops.length + 1) st ops matches some []

end Marks
