import Theory.Upright

/-!
# Neighbours in a nearly upright grid

`X, Y` is the step from the centre of one square to the centre of the other. Each centre is within
`D` of the centre of its cell, so the step is within `2 D` of a whole step of the grid.
-/

namespace Theory

/-- The error in one contact, for tilts up to `ε` and displacements up to `D`. -/
noncomputable def slack (D ε : ℝ) : ℝ := 2 * D * ε + 3 / 2 * ε ^ 2

/-- What `apart` says about the step `(X, Y)` between squares with sines `a` and `b`. -/
def Sep (ε a b X Y : ℝ) : Prop :=
  ∃ c s E : ℝ, Small ε c s ∧ (s = a ∨ s = b) ∧ E = 1 + |a - b| / 2 - 3 / 2 * ε ^ 2 ∧
    (E ≤ X * c + Y * s ∨ E ≤ -X * s + Y * c ∨ E ≤ -X * c - Y * s ∨ E ≤ X * s - Y * c)

/-- Products of a small number with a sine or cosine. -/
theorem prods {ε D c s Z z : ℝ} (hD : 0 ≤ D) (A : Small ε c s) (hc : 0 ≤ c) (h : |Z - z| ≤ 2 * D) :
    (Z - z) * s ≤ 2 * D * ε ∧ -(2 * D * ε) ≤ (Z - z) * s ∧ (Z - z) * c ≤ 2 * D ∧
      -(2 * D) ≤ (Z - z) * c := by
  have h1 : |(Z - z) * s| ≤ 2 * D * ε := by
    rw [abs_mul]; exact mul_le_mul h A.sin (abs_nonneg _) (by linarith)
  have h2 : |(Z - z) * c| ≤ 2 * D := by
    rw [abs_mul, abs_of_nonneg hc]
    calc |Z - z| * c ≤ |Z - z| * 1 := mul_le_mul_of_nonneg_left A.le (abs_nonneg _)
      _ ≤ 2 * D := by linarith
  exact ⟨(abs_le.1 h1).2, (abs_le.1 h1).1, (abs_le.1 h2).2, (abs_le.1 h2).1⟩

variable {ε D a b X Y : ℝ}

/-- Facts used in every case below. -/
theorem facts (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (hD : 0 ≤ D) (hD' : D ≤ 1 / 8) :
    0 ≤ D * ε ∧ D * ε ≤ 1 / 64 ∧ 0 ≤ ε ^ 2 ∧ ε ^ 2 ≤ 1 / 64 := by
  refine ⟨mul_nonneg hD hε, ?_, sq_nonneg _, ?_⟩ <;> nlinarith

theorem not_same (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (hD : 0 ≤ D) (hD' : D ≤ 1 / 8)
    (h : Sep ε a b X Y) (hX : |X - 0| ≤ 2 * D) (hY : |Y - 0| ≤ 2 * D) : False := by
  obtain ⟨f1, f2, f3, f4⟩ := facts hε hε' hD hD'
  obtain ⟨c, s, E, A, -, hE, h⟩ := h
  have hc : 0 ≤ c := by linarith [A.ge]
  obtain ⟨x1, x2, x3, x4⟩ := prods hD A hc hX
  obtain ⟨y1, y2, y3, y4⟩ := prods hD A hc hY
  have := abs_nonneg (a - b)
  rcases h with h | h | h | h <;> linarith

/-- Neighbours in a row. -/
theorem beside (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (hD : 0 ≤ D) (hD' : D ≤ 1 / 8)
    (h : Sep ε a b X Y) (hX : |X - 1| ≤ 2 * D) (hY : |Y - 0| ≤ 2 * D) :
    1 + |a - b| / 2 - slack D ε ≤ X := by
  obtain ⟨f1, f2, f3, f4⟩ := facts hε hε' hD hD'
  obtain ⟨c, s, E, A, -, hE, h⟩ := h
  have hc : 0 ≤ c := by linarith [A.ge]
  obtain ⟨x1, x2, x3, x4⟩ := prods hD A hc hX
  obtain ⟨y1, y2, y3, y4⟩ := prods hD A hc hY
  have := abs_nonneg (a - b)
  have s1 := abs_le.1 A.sin
  have hX0 : 0 ≤ X := by linarith [(abs_le.1 hX).1]
  have hXc := mul_nonneg hX0 (sub_nonneg.2 A.le)
  have := A.ge
  have := A.le
  unfold slack
  rcases h with h | h | h | h
  · linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith

/-- Neighbours in a column. -/
theorem above (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (hD : 0 ≤ D) (hD' : D ≤ 1 / 8)
    (h : Sep ε a b X Y) (hX : |X - 0| ≤ 2 * D) (hY : |Y - 1| ≤ 2 * D) :
    1 + |a - b| / 2 - slack D ε ≤ Y := by
  obtain ⟨f1, f2, f3, f4⟩ := facts hε hε' hD hD'
  obtain ⟨c, s, E, A, -, hE, h⟩ := h
  have hc : 0 ≤ c := by linarith [A.ge]
  obtain ⟨x1, x2, x3, x4⟩ := prods hD A hc hX
  obtain ⟨y1, y2, y3, y4⟩ := prods hD A hc hY
  have := abs_nonneg (a - b)
  have s1 := abs_le.1 A.sin
  have hY0 : 0 ≤ Y := by linarith [(abs_le.1 hY).1]
  have hYc := mul_nonneg hY0 (sub_nonneg.2 A.le)
  have := A.ge
  have := A.le
  unfold slack
  rcases h with h | h | h | h
  · exfalso; linarith
  · linarith
  · exfalso; linarith
  · exfalso; linarith

/-- A sine of one of the two squares lies between them. -/
theorem between {s : ℝ} (h : s = a ∨ s = b) :
    s ≤ (a + b) / 2 + |a - b| / 2 ∧ (a + b) / 2 - |a - b| / 2 ≤ s := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  rcases h with rfl | rfl <;> constructor <;> linarith

/-- Neighbours across a corner, the second up and to the right. -/
theorem corner (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (hD : 0 ≤ D) (hD' : D ≤ 1 / 8)
    (h : Sep ε a b X Y) (hX : |X - 1| ≤ 2 * D) (hY : |Y - 1| ≤ 2 * D) :
    1 - (a + b) / 2 - slack D ε ≤ X ∨ 1 + (a + b) / 2 - slack D ε ≤ Y := by
  obtain ⟨f1, f2, f3, f4⟩ := facts hε hε' hD hD'
  obtain ⟨c, s, E, A, hs, hE, h⟩ := h
  obtain ⟨m1, m2⟩ := between hs
  have hc : 0 ≤ c := by linarith [A.ge]
  obtain ⟨x1, x2, x3, x4⟩ := prods hD A hc hX
  obtain ⟨y1, y2, y3, y4⟩ := prods hD A hc hY
  have := abs_nonneg (a - b)
  have s1 := abs_le.1 A.sin
  have hX0 : 0 ≤ X := by linarith [(abs_le.1 hX).1]
  have hXc := mul_nonneg hX0 (sub_nonneg.2 A.le)
  have hY0 : 0 ≤ Y := by linarith [(abs_le.1 hY).1]
  have hYc := mul_nonneg hY0 (sub_nonneg.2 A.le)
  have := A.ge
  have := A.le
  unfold slack
  rcases h with h | h | h | h
  · left; linarith
  · right; linarith
  · exfalso; linarith
  · exfalso; linarith

/-- Neighbours across a corner, the second up and to the left. -/
theorem corner' (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (hD : 0 ≤ D) (hD' : D ≤ 1 / 8)
    (h : Sep ε a b X Y) (hX : |X - -1| ≤ 2 * D) (hY : |Y - 1| ≤ 2 * D) :
    1 + (a + b) / 2 - slack D ε ≤ -X ∨ 1 - (a + b) / 2 - slack D ε ≤ Y := by
  obtain ⟨f1, f2, f3, f4⟩ := facts hε hε' hD hD'
  obtain ⟨c, s, E, A, hs, hE, h⟩ := h
  obtain ⟨m1, m2⟩ := between hs
  have hc : 0 ≤ c := by linarith [A.ge]
  obtain ⟨x1, x2, x3, x4⟩ := prods hD A hc hX
  obtain ⟨y1, y2, y3, y4⟩ := prods hD A hc hY
  have := abs_nonneg (a - b)
  have s1 := abs_le.1 A.sin
  have hX0 : 0 ≤ -X := by linarith [(abs_le.1 hX).2]
  have hXc := mul_nonneg hX0 (sub_nonneg.2 A.le)
  have hY0 : 0 ≤ Y := by linarith [(abs_le.1 hY).1]
  have hYc := mul_nonneg hY0 (sub_nonneg.2 A.le)
  have := A.ge
  have := A.le
  unfold slack
  rcases h with h | h | h | h
  · exfalso; linarith
  · right; linarith
  · left; linarith
  · exfalso; linarith

end Theory
