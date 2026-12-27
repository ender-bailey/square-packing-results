import Theory.Pair

/-!
# The other three walls

`row_packing` is stated for a row that starts at the left wall. A packing can be mirrored from left
to right, and its two coordinates can be exchanged. Both change the sign of every tilt. This gives
the same rule for the right wall and for columns from the bottom and from the top.
-/

namespace Theory

open Sq26

/-- A map that carries squares to squares of the opposite tilt, and the board to itself. -/
theorem carry {n : ℕ} {L : ℝ} {p q : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (f : ℝ × ℝ → ℝ × ℝ) (hb : ∀ z, f z ∈ board L → z ∈ board L)
    (hu : ∀ i z, z ∈ unitSquare (q i) (-θ i) → f z ∈ unitSquare (p i) (θ i))
    (ho : ∀ i z, z ∈ openSquare (q i) (-θ i) → f z ∈ openSquare (p i) (θ i)) :
    IsPacking n L q fun i => -θ i :=
  ⟨fun i z hz => hb z (P.inside i (hu i z hz)), fun i j hij => Set.disjoint_left.2 fun z h1 h2 =>
    Set.disjoint_left.1 (P.disjoint i j hij) (ho i z h1) (ho j z h2)⟩

/-- Exchanging the two coordinates gives a packing. -/
theorem swap {n : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ) :
    IsPacking n L (fun i => ((p i).2, (p i).1)) fun i => -θ i := by
  have e1 : ∀ i z, ucoord ((p i).2, (p i).1) (-θ i) z = vcoord (p i) (θ i) (z.2, z.1) := fun i z => by
    simp only [ucoord, vcoord, Real.cos_neg, Real.sin_neg]; ring
  have e2 : ∀ i z, vcoord ((p i).2, (p i).1) (-θ i) z = ucoord (p i) (θ i) (z.2, z.1) := fun i z => by
    simp only [ucoord, vcoord, Real.cos_neg, Real.sin_neg]; ring
  refine carry P (fun z => (z.2, z.1)) (fun z h => ?_) (fun i z h => ?_) (fun i z h => ?_)
  · obtain ⟨a, b, c, d⟩ := h
    exact ⟨c, d, a, b⟩
  · obtain ⟨h1, h2⟩ := h
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := h
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨h2, h1⟩

/-- The mirror image of a packing, left to right, is a packing. -/
theorem mirror {n : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ) :
    IsPacking n L (fun i => (L - (p i).1, (p i).2)) fun i => -θ i := by
  have e1 : ∀ i z, ucoord (L - (p i).1, (p i).2) (-θ i) z = -ucoord (p i) (θ i) (L - z.1, z.2) :=
    fun i z => by simp only [ucoord, Real.cos_neg, Real.sin_neg]; ring
  have e2 : ∀ i z, vcoord (L - (p i).1, (p i).2) (-θ i) z = vcoord (p i) (θ i) (L - z.1, z.2) :=
    fun i z => by simp only [vcoord, Real.cos_neg, Real.sin_neg]; ring
  refine carry P (fun z => (L - z.1, z.2)) (fun z h => ?_) (fun i z h => ?_) (fun i z h => ?_)
  · obtain ⟨a, b, c, d⟩ := h
    dsimp only at a b c d
    exact ⟨by linarith, by linarith, c, d⟩
  · obtain ⟨h1, h2⟩ := h
    rw [e1, abs_neg] at h1
    rw [e2] at h2
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := h
    rw [e1, abs_neg] at h1
    rw [e2] at h2
    exact ⟨h1, h2⟩

theorem tan_half_neg (x : ℝ) : Real.tan (-x / 2) = -Real.tan (x / 2) := by
  rw [neg_div, Real.tan_neg]

/-- `row_packing` from the right wall: `σ 0, …, σ m` run from right to left. -/
theorem row_right {n m : ℕ} {L W : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hW : W ^ 2 + 2 * W = 1) (W0 : 0 ≤ W) (hθ : ∀ i, |Real.sin (θ i)| ≤ Real.cos (θ i))
    {σ : ℕ → Fin n} (hσ : ∀ i < m, σ i ≠ σ (i + 1))
    (hx : ∀ i < m, (p (σ (i + 1))).1 ≤ (p (σ i)).1)
    (hy : ∀ i ≤ m, ∀ j ≤ m, (p (σ i)).2 - (p (σ j)).2 ≤ W) {j : ℕ} (hj : j ≤ m) :
    (∀ r, Climb (fun i => (p (σ i)).2) (fun i => -Real.tan (θ (σ i) / 2)) j r →
      Pushed (L - (p (σ j)).1 - (j + 1 / 2) - wt (Real.tan (θ (σ j) / 2)))
        (-Real.tan (θ (σ j) / 2)) r) ∧
    j + 1 / 2 + Ft (Real.tan (θ (σ j) / 2)) / 2 ≤ L - (p (σ j)).1 := by
  have h := row_packing (mirror P) hW W0 (fun i => by rw [Real.sin_neg, abs_neg, Real.cos_neg]; exact hθ i)
    hσ (fun i hi => sub_le_sub_left (hx i hi) L) hy hj
  simpa only [tan_half_neg, wt_neg, Ft_neg] using h

/-- `row_packing` for a column from the bottom wall: `σ 0, …, σ m` run upwards. -/
theorem column_packing {n m : ℕ} {L W : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ)
    (hW : W ^ 2 + 2 * W = 1) (W0 : 0 ≤ W) (hθ : ∀ i, |Real.sin (θ i)| ≤ Real.cos (θ i))
    {σ : ℕ → Fin n} (hσ : ∀ i < m, σ i ≠ σ (i + 1))
    (hy : ∀ i < m, (p (σ i)).2 ≤ (p (σ (i + 1))).2)
    (hx : ∀ i ≤ m, ∀ j ≤ m, (p (σ i)).1 - (p (σ j)).1 ≤ W) {j : ℕ} (hj : j ≤ m) :
    (∀ r, Climb (fun i => (p (σ i)).1) (fun i => -Real.tan (θ (σ i) / 2)) j r →
      Pushed ((p (σ j)).2 - (j + 1 / 2) - wt (Real.tan (θ (σ j) / 2)))
        (-Real.tan (θ (σ j) / 2)) r) ∧
    j + 1 / 2 + Ft (Real.tan (θ (σ j) / 2)) / 2 ≤ (p (σ j)).2 := by
  have h := row_packing (swap P) hW W0 (fun i => by rw [Real.sin_neg, abs_neg, Real.cos_neg]; exact hθ i)
    hσ hy hx hj
  simpa only [tan_half_neg, wt_neg, Ft_neg] using h

/-- `row_packing` for a column from the top wall: `σ 0, …, σ m` run downwards. -/
theorem column_top {n m : ℕ} {L W : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ)
    (hW : W ^ 2 + 2 * W = 1) (W0 : 0 ≤ W) (hθ : ∀ i, |Real.sin (θ i)| ≤ Real.cos (θ i))
    {σ : ℕ → Fin n} (hσ : ∀ i < m, σ i ≠ σ (i + 1))
    (hy : ∀ i < m, (p (σ (i + 1))).2 ≤ (p (σ i)).2)
    (hx : ∀ i ≤ m, ∀ j ≤ m, (p (σ i)).1 - (p (σ j)).1 ≤ W) {j : ℕ} (hj : j ≤ m) :
    (∀ r, Climb (fun i => (p (σ i)).1) (fun i => Real.tan (θ (σ i) / 2)) j r →
      Pushed (L - (p (σ j)).2 - (j + 1 / 2) - wt (Real.tan (θ (σ j) / 2)))
        (Real.tan (θ (σ j) / 2)) r) ∧
    j + 1 / 2 + Ft (Real.tan (θ (σ j) / 2)) / 2 ≤ L - (p (σ j)).2 := by
  have h := row_right (swap P) hW W0 (fun i => by rw [Real.sin_neg, abs_neg, Real.cos_neg]; exact hθ i)
    hσ hy hx hj
  simpa only [tan_half_neg, wt_neg, Ft_neg, neg_neg] using h

end Theory
