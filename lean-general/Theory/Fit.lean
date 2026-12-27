import Sq26Lean.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Squares in a region

`Fit n R` says that `n` open unit squares, no two of them overlapping, lie in the region `R`. Three rules build
packings of any size without a list of coordinates: a larger region is fine, disjoint regions add up, and a
region may be turned and shifted. `Fit.packs` leads back to `Sq26.Packs`.
-/

namespace Theory

open Sq26

/-- `n` unit squares with disjoint interiors have their interiors in `R`. -/
def Fit (n : ℕ) (R : Set Pt) : Prop :=
  ∃ (c : Fin n → Pt) (θ : Fin n → ℝ), (∀ i, openSquare (c i) (θ i) ⊆ R) ∧
    ∀ i j, i ≠ j → Disjoint (openSquare (c i) (θ i)) (openSquare (c j) (θ j))

/-- The open rectangle from `x` to `X` and from `y` to `Y`. -/
def rect (x X y Y : ℝ) : Set Pt := {z | (x < z.1 ∧ z.1 < X) ∧ y < z.2 ∧ z.2 < Y}

/-- The coordinates of `z` in axes that start at `v` and are turned by `φ`. -/
noncomputable def seen (φ : ℝ) (v z : Pt) : Pt :=
  ((z.1 - v.1) * Real.cos φ + (z.2 - v.2) * Real.sin φ, -(z.1 - v.1) * Real.sin φ + (z.2 - v.2) * Real.cos φ)

/-- If the open unit square lies in the open square of side `L`, the closed one lies in the closed one. -/
theorem closed_of_open {c : Pt} {φ L : ℝ} (h : openSquare c φ ⊆ rect 0 L 0 L) : unitSquare c φ ⊆ board L := by
  intro z hz
  have close : ∀ t : ℝ, 0 ≤ t → t < 1 →
      (c.1 + t * (z.1 - c.1), c.2 + t * (z.2 - c.2)) ∈ rect 0 L 0 L := fun t t0 t1 => by
    apply h
    have b : ∀ r : ℝ, |r| ≤ 1 / 2 → |t * r| < 1 / 2 := fun r hr => by
      rw [abs_mul, abs_of_nonneg t0]; nlinarith [abs_nonneg r]
    have b1 := b _ hz.1
    have b2 := b _ hz.2
    refine ⟨?_, ?_⟩
    · convert b1 using 2; simp only [ucoord]; ring
    · convert b2 using 2; simp only [vcoord]; ring
  have low : ∀ a b : ℝ, (∀ t : ℝ, 0 ≤ t → t < 1 → 0 < a + t * (b - a)) → 0 ≤ b := fun a b H => by
    by_contra hb
    push Not at hb
    have a0 := H 0 le_rfl one_pos
    rw [zero_mul, add_zero] at a0
    have := H (a / (a - b)) (div_nonneg a0.le (by linarith)) (by rw [div_lt_one (by linarith)]; linarith)
    have e : a + a / (a - b) * (b - a) = 0 := by
      have : a - b ≠ 0 := by linarith
      field_simp; ring
    linarith
  refine ⟨low c.1 _ fun t t0 t1 => (close t t0 t1).1.1, ?_,
    low c.2 _ fun t t0 t1 => (close t t0 t1).2.1, ?_⟩
  · have := low (L - c.1) (L - z.1) fun t t0 t1 => by linarith [(close t t0 t1).1.2]
    linarith
  · have := low (L - c.2) (L - z.2) fun t t0 t1 => by linarith [(close t t0 t1).2.2]
    linarith

namespace Fit

variable {n m : ℕ} {R S : Set Pt}

theorem mono (h : Fit n R) (s : R ⊆ S) : Fit n S := by
  obtain ⟨c, θ, h1, h2⟩ := h
  exact ⟨c, θ, fun i => (h1 i).trans s, h2⟩

theorem zero : Fit 0 R := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem add (h : Fit n R) (h' : Fit m S) (d : Disjoint R S) : Fit (n + m) (R ∪ S) := by
  obtain ⟨c, θ, h1, h2⟩ := h
  obtain ⟨c', θ', h1', h2'⟩ := h'
  refine ⟨Fin.append c c', Fin.append θ θ', fun i => ?_, fun i j => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using (h1 i).trans Set.subset_union_left
    · simpa using (h1' i).trans Set.subset_union_right
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro ne <;> simp only [Fin.append_left, Fin.append_right]
    · exact h2 i j fun e => ne (by rw [e])
    · exact d.mono (h1 i) (h1' j)
    · exact (d.mono (h1 j) (h1' i)).symm
    · exact h2' i j fun e => ne (by rw [e])

/-- Turn by `φ`, then shift by `v`. -/
theorem move (h : Fit n R) (φ : ℝ) (v : Pt) : Fit n {z | seen φ v z ∈ R} := by
  obtain ⟨c, θ, h1, h2⟩ := h
  have unit := Real.cos_sq_add_sin_sq φ
  let g : Pt → Pt := fun p =>
    (v.1 + p.1 * Real.cos φ - p.2 * Real.sin φ, v.2 + p.1 * Real.sin φ + p.2 * Real.cos φ)
  have key : ∀ i z, z ∈ openSquare (g (c i)) (θ i + φ) ↔ seen φ v z ∈ openSquare (c i) (θ i) := fun i z => by
    have e1 : ucoord (g (c i)) (θ i + φ) z = ucoord (c i) (θ i) (seen φ v z) := by
      simp only [ucoord, seen, g, Real.cos_add, Real.sin_add]
      linear_combination -((c i).1 * Real.cos (θ i) + (c i).2 * Real.sin (θ i)) * unit
    have e2 : vcoord (g (c i)) (θ i + φ) z = vcoord (c i) (θ i) (seen φ v z) := by
      simp only [vcoord, seen, g, Real.cos_add, Real.sin_add]
      linear_combination ((c i).1 * Real.sin (θ i) - (c i).2 * Real.cos (θ i)) * unit
    simp only [openSquare, Set.mem_ofPred_eq, e1, e2]
  refine ⟨fun i => g (c i), fun i => θ i + φ, fun i z hz => h1 i ((key i z).1 hz), fun i j ne => ?_⟩
  exact Set.disjoint_left.2 fun z hi hj => Set.disjoint_left.1 (h2 i j ne) ((key i z).1 hi) ((key j z).1 hj)

theorem shift {W H : ℝ} (h : Fit n (rect 0 W 0 H)) (x y : ℝ) : Fit n (rect x (x + W) y (y + H)) := by
  refine (h.move 0 (x, y)).mono fun z hz => ?_
  simp only [seen, rect, Set.mem_ofPred_eq, Real.cos_zero, Real.sin_zero] at hz ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem row (a : ℕ) : Fit a (rect 0 a 0 1) := by
  refine ⟨fun i => ((i : ℕ) + 1 / 2, 1 / 2), fun _ => 0, fun i z hz => ?_, fun i j ne => ?_⟩
  · have : ((i : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast i.2
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    simp only [openSquare, ucoord, vcoord, rect, Set.mem_ofPred_eq, Real.cos_zero, Real.sin_zero, abs_lt] at hz ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine Set.disjoint_left.2 fun z hi hj => ?_
    simp only [openSquare, ucoord, vcoord, Set.mem_ofPred_eq, Real.cos_zero, Real.sin_zero, abs_lt] at hi hj
    have h1 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith [hi.1.1, hj.1.2]
    have h2 : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith [hj.1.1, hi.1.2]
    have h1 : (i : ℕ) < j + 1 := by exact_mod_cast h1
    have h2 : (j : ℕ) < i + 1 := by exact_mod_cast h2
    exact ne (Fin.ext (by omega))

/-- The full grid. -/
theorem grid (a b : ℕ) : Fit (a * b) (rect 0 a 0 b) := by
  induction b with
  | zero => exact zero
  | succ b ih =>
    refine (ih.add ((row a).shift 0 b) ?_).mono ?_
    · exact Set.disjoint_left.2 fun z h h' => by linarith [h.2.2, h'.2.1]
    · have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      rintro z (⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) <;> push_cast
      · exact ⟨h1, h2, by linarith⟩
      · exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩

/-- Squares in an open square of side `L` are a packing in the closed one. -/
theorem packs {L : ℝ} (h : Fit n (rect 0 L 0 L)) : Packs n L := by
  obtain ⟨c, θ, h1, h2⟩ := h
  exact ⟨c, θ, fun i => closed_of_open (h1 i), h2⟩

end Fit

end Theory
