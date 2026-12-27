import Theory.Upright

/-!
# Quarter turns

A square may be turned by a right angle without changing it, so every packing can be written with
angles whose cosine is at least the size of their sine.
-/

namespace Theory

open Sq26

/-- A quarter turn does not change a square. -/
theorem quarter (p : ℝ × ℝ) (θ : ℝ) : unitSquare p (θ + Real.pi / 2) = unitSquare p θ ∧
    openSquare p (θ + Real.pi / 2) = openSquare p θ := by
  have e1 : ∀ z, ucoord p (θ + Real.pi / 2) z = vcoord p θ z := fun z => by
    simp only [ucoord, vcoord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  have e2 : ∀ z, vcoord p (θ + Real.pi / 2) z = -ucoord p θ z := fun z => by
    simp only [ucoord, vcoord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  constructor <;> ext z
  · show (|_| ≤ _ ∧ |_| ≤ _) ↔ (|_| ≤ _ ∧ |_| ≤ _)
    rw [e1, e2, abs_neg, and_comm]
  · show (|_| < _ ∧ |_| < _) ↔ (|_| < _ ∧ |_| < _)
    rw [e1, e2, abs_neg, and_comm]

theorem quarters (p : ℝ × ℝ) (θ : ℝ) (z : ℤ) : unitSquare p (θ + z * (Real.pi / 2)) = unitSquare p θ ∧
    openSquare p (θ + z * (Real.pi / 2)) = openSquare p θ := by
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have := quarter p (θ + (i : ℤ) * (Real.pi / 2))
    rw [ih.1, ih.2] at this
    rw [show θ + ((i : ℤ) + 1 : ℤ) * (Real.pi / 2) = θ + (i : ℤ) * (Real.pi / 2) + Real.pi / 2 by
      push_cast; ring]
    exact this
  | pred i ih =>
    have := quarter p (θ + (-(i : ℤ) - 1 : ℤ) * (Real.pi / 2))
    rw [show θ + (-(i : ℤ) - 1 : ℤ) * (Real.pi / 2) + Real.pi / 2 =
      θ + (-(i : ℤ) : ℤ) * (Real.pi / 2) by push_cast; ring, ih.1, ih.2] at this
    exact ⟨this.1.symm, this.2.symm⟩

theorem turn {n : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (z : Fin n → ℤ) : IsPacking n L p fun i => θ i + z i * (Real.pi / 2) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [(quarters _ _ _).1]; exact P.inside i
  · rw [(quarters _ _ _).2, (quarters _ _ _).2]; exact P.disjoint i j hij

/-- Each angle has a quarter turn that makes the cosine at least the size of the sine. -/
theorem exists_turn (θ : ℝ) : ∃ z : ℤ,
    |Real.sin (θ + z * (Real.pi / 2))| ≤ Real.cos (θ + z * (Real.pi / 2)) ∧
    |Real.cos θ| + |Real.sin θ| =
      Real.cos (θ + z * (Real.pi / 2)) + |Real.sin (θ + z * (Real.pi / 2))| ∧
    |(|Real.cos θ| - |Real.sin θ|)| =
      Real.cos (θ + z * (Real.pi / 2)) - |Real.sin (θ + z * (Real.pi / 2))| := by
  rcases le_total |Real.sin θ| |Real.cos θ| with h | h
  · rcases le_total 0 (Real.cos θ) with h0 | h0
    · refine ⟨0, ?_⟩
      rw [abs_of_nonneg h0] at h ⊢
      rw [Int.cast_zero, zero_mul, add_zero]
      exact ⟨h, rfl, abs_of_nonneg (by linarith)⟩
    · refine ⟨2, ?_⟩
      rw [abs_of_nonpos h0] at h ⊢
      have e : θ + ((2 : ℤ) : ℝ) * (Real.pi / 2) = θ + Real.pi := by push_cast; ring
      rw [e, Real.sin_add_pi, Real.cos_add_pi, abs_neg]
      exact ⟨h, rfl, abs_of_nonneg (by linarith)⟩
  · rcases le_total 0 (Real.sin θ) with h0 | h0
    · refine ⟨-1, ?_⟩
      rw [abs_of_nonneg h0] at h ⊢
      have e : θ + ((-1 : ℤ) : ℝ) * (Real.pi / 2) = θ - Real.pi / 2 := by push_cast; ring
      rw [e, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two, abs_neg]
      refine ⟨h, add_comm _ _, ?_⟩
      rw [abs_of_nonpos (by linarith)]; ring
    · refine ⟨1, ?_⟩
      rw [abs_of_nonpos h0] at h ⊢
      have e : θ + ((1 : ℤ) : ℝ) * (Real.pi / 2) = θ + Real.pi / 2 := by push_cast; ring
      rw [e, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
      refine ⟨h, add_comm _ _, ?_⟩
      rw [abs_of_nonpos (by linarith)]; ring

end Theory
