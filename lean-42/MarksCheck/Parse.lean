/- Reading the set-up and the proof trees. Nothing here needs to be trusted for a tree:
a misread tree is only another proposal. The set-up is stated in full in the theorem. -/
import MarksCheck.Core

namespace Marks

open SqCheck

/-- All integers in the text, split at anything that is not a digit or a minus sign. -/
def ints (s : String) : Array Int := Id.run do
  let mut out : Array Int := #[]
  let mut v : Nat := 0
  let mut neg := false
  let mut inside := false
  for b in s.toUTF8 do
    if 48 ≤ b && b ≤ 57 then
      v := 10 * v + (b - 48).toNat
      inside := true
    else
      if inside then out := out.push (if neg then -(v : Int) else v)
      v := 0
      inside := false
      neg := b == 45
  if inside then out := out.push (if neg then -(v : Int) else v)
  return out

/-- `seats L.n L.d rho.n rho.d #marks (x.n x.d y.n y.d)* #grid (n d)*` -/
def readSetup (s : String) : Setup := Id.run do
  let a := ints s
  let g (i : Nat) := a.getD i 0
  let n := (g 5).toNat
  let m := (g (6 + 4 * n)).toNat
  return {
    seats := (g 0).toNat, L := ⟨g 1, g 2⟩, rho := ⟨g 3, g 4⟩
    marks := (List.range n).map fun i =>
      (⟨g (6 + 4 * i), g (7 + 4 * i)⟩, ⟨g (8 + 4 * i), g (9 + 4 * i)⟩)
    grid := (List.range m).map fun i => (g (7 + 4 * n + 2 * i), g (8 + 4 * n + 2 * i)) }

/-- Trees: `#unused unused* #numbers numbers*` again and again. Operations are coded as
`0 j #is is*`, `1 ax v1 v2 #six six* #js js*`, `2 i ax v`, `3 i ax v`, `4 i`,
`5 ax v #seven seven*`. -/
def readOps (a : Array Int) (lo hi : Nat) : List Op := Id.run do
  let mut out : Array Op := #[]
  let mut p := lo
  let g (i : Nat) := a.getD i 0
  let nat (i : Nat) := (a.getD i 0).toNat
  let list (i : Nat) := (List.range (nat i)).map fun k => nat (i + 1 + k)
  for _ in [lo:hi] do
    if p ≥ hi then break
    match nat p with
    | 0 => out := out.push (.pair (nat (p + 1)) (list (p + 2))); p := p + 3 + nat (p + 2)
    | 1 =>
      let q := p + 5 + nat (p + 4)
      out := out.push (.crop (nat (p + 1)) (nat (p + 2)) (nat (p + 3)) (list (p + 4)) (list q))
      p := q + 1 + nat q
    | 2 => out := out.push (.part (nat (p + 1)) (nat (p + 2)) (nat (p + 3))); p := p + 4
    | 3 => out := out.push (.halve (nat (p + 1)) (nat (p + 2)) (nat (p + 3))); p := p + 4
    | 4 => out := out.push (.dead (nat (p + 1))); p := p + 2
    | _ => out := out.push (.full (nat (p + 1)) (nat (p + 2)) (list (p + 3))); p := p + 4 + nat (p + 3)
  return out.toList

def readTrees (s : String) : List (List Nat × List Op) := Id.run do
  let a := ints s
  let mut out := #[]
  let mut p := 0
  for _ in [0:a.size] do
    if p ≥ a.size then break
    let u := (a.getD p 0).toNat
    let un := (List.range u).map fun k => (a.getD (p + 1 + k) 0).toNat
    let q := p + 1 + u
    let m := (a.getD q 0).toNat
    out := out.push (un, readOps a (q + 1) (q + 1 + m))
    p := q + 1 + m
  return out.toList

end Marks
