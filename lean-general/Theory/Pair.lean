import Theory.Row
import Theory.Upright

/-!
# Two squares that do not overlap, with any tilts

`sides`: a side direction of one of the squares separates them, with the distance `Nt` of `Row.lean`.
`pair_rule`: what this says about the offsets of the two squares from their cells.
-/

namespace Theory

open Sq26

noncomputable section

/-- A side direction of the square with half-angle tangent `p` separates it from the one with `o`.
The second square is `(dx, dy)` away from the first. -/
def SideSep (p o dx dy : ℝ) : Prop :=
  Nt p o ≤ dx + qt p * dy ∨ Nt p o ≤ -(dx + qt p * dy) ∨
  Nt p o ≤ dy - qt p * dx ∨ Nt p o ≤ -(dy - qt p * dx)

/-- Sine and cosine from the half angle, for a square turned so that `|sin| ≤ cos`. -/
theorem half_angle {θ : ℝ} (h : |Real.sin θ| ≤ Real.cos θ) :
    Real.cos θ = (1 - Real.tan (θ / 2) ^ 2) / (1 + Real.tan (θ / 2) ^ 2) ∧
    Real.sin θ = 2 * Real.tan (θ / 2) / (1 + Real.tan (θ / 2) ^ 2) := by
  have h1 := Real.cos_sq_add_sin_sq (θ / 2)
  have h2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have h3 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have h4 : Real.cos (θ / 2) ≠ 0 := fun h0 => by
    rw [h0] at h2
    linarith [abs_nonneg (Real.sin θ)]
  have e : 1 + Real.tan (θ / 2) ^ 2 = 1 / Real.cos (θ / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp; linarith
  rw [e, Real.tan_eq_sin_div_cos, h2, h3]
  constructor
  · field_simp; linear_combination h1
  · field_simp

theorem half_le {W θ : ℝ} (hW : W ^ 2 + 2 * W = 1) (W0 : 0 ≤ W) (h : |Real.sin θ| ≤ Real.cos θ) :
    |Real.tan (θ / 2)| ≤ W := by
  obtain ⟨e1, e2⟩ := half_angle h
  set t := Real.tan (θ / 2)
  have d : 0 < 1 + t ^ 2 := by positivity
  rw [e1, e2, abs_div, abs_of_pos d, div_le_div_iff_of_pos_right d, abs_mul, abs_two, ← sq_abs] at h
  by_contra hc
  nlinarith [not_le.1 hc]

/-- A square inside the board stays at least `1/2 + w` away from the left wall. -/
theorem wall_half {L θ : ℝ} {p : ℝ × ℝ} (h : |Real.sin θ| ≤ Real.cos θ)
    (hp : unitSquare p θ ⊆ board L) : 1 / 2 + wt (Real.tan (θ / 2)) ≤ p.1 ∧
      p.1 ≤ L - (1 / 2 + wt (Real.tan (θ / 2))) ∧ 1 / 2 + wt (Real.tan (θ / 2)) ≤ p.2 ∧
      p.2 ≤ L - (1 / 2 + wt (Real.tan (θ / 2))) := by
  obtain ⟨e1, e2⟩ := half_angle h
  have e : (Real.cos θ + |Real.sin θ|) / 2 = 1 / 2 + wt (Real.tan (θ / 2)) := by
    rw [e1, e2]
    set t := Real.tan (θ / 2)
    have d : 0 < 1 + t ^ 2 := by positivity
    unfold wt
    rw [abs_div, abs_of_pos d, abs_mul, abs_two]
    field_simp
    linear_combination 2 * sq_abs t
  have := wall hp
  rwa [e] at this

theorem sep_of_side {W α β : ℝ} (hW : W ^ 2 + 2 * W = 1) (W0 : 0 ≤ W)
    (hα : |Real.sin α| ≤ Real.cos α) (hβ : |Real.sin β| ≤ Real.cos β) {d : ℝ × ℝ} (q : Fin 4)
    (h : 1 / 2 + Marks.hw β (Marks.side q α) ≤ Marks.dt (Marks.side q α) d) :
    SideSep (Real.tan (α / 2)) (Real.tan (β / 2)) d.1 d.2 := by
  obtain ⟨a1, a2⟩ := half_angle hα
  obtain ⟨b1, b2⟩ := half_angle hβ
  have ha := half_le hW W0 hα
  have hb := half_le hW W0 hβ
  set a := Real.tan (α / 2)
  set b := Real.tan (β / 2)
  have d1 := den_pos hW ha
  have d2 := den_pos hW hb
  have d3 : 0 < 1 + a ^ 2 := by positivity
  have d4 : 0 < 1 + b ^ 2 := by positivity
  have hW1 : W ≤ 1 / 2 := by nlinarith
  have hm : |a * b| ≤ W * W := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) W0
  have hab : 0 < 1 + a * b := by
    nlinarith [neg_abs_le (a * b)]
  have hw : Marks.hw β (Marks.side q α) = (1 + a * b) * (1 + a * b + |a - b|) /
      ((1 + a ^ 2) * (1 + b ^ 2)) - 1 / 2 := by
    have k : (|Real.cos β * Real.cos α + Real.sin β * Real.sin α| +
        |-Real.sin β * Real.cos α + Real.cos β * Real.sin α|) / 2 =
        (1 + a * b) * (1 + a * b + |a - b|) / ((1 + a ^ 2) * (1 + b ^ 2)) - 1 / 2 := by
      have k1 : Real.cos β * Real.cos α + Real.sin β * Real.sin α =
          ((1 + a * b) ^ 2 - (a - b) ^ 2) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
        rw [a1, a2, b1, b2]; field_simp; ring
      have k2 : -Real.sin β * Real.cos α + Real.cos β * Real.sin α =
          2 * (1 + a * b) * (a - b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
        rw [a1, a2, b1, b2]; field_simp; ring
      have k3 : 0 ≤ (1 + a * b) ^ 2 - (a - b) ^ 2 := by
        have h5 := abs_le.1 ha
        have h6 := abs_le.1 hb
        have : (1 + a * b) ^ 2 - (a - b) ^ 2 =
          (1 + a * b - (a - b)) * (1 + a * b + (a - b)) := by ring
        rw [this]
        exact mul_nonneg (by nlinarith [neg_abs_le (a * b)]) (by nlinarith [neg_abs_le (a * b)])
      rw [k1, k2, abs_div, abs_div, abs_of_nonneg k3, abs_mul (2 * (1 + a * b)),
        abs_of_pos (mul_pos two_pos hab), abs_of_pos (mul_pos d3 d4)]
      field_simp
      ring
    rw [← k]
    set X := Real.cos β * Real.cos α + Real.sin β * Real.sin α with hX
    set Y := -Real.sin β * Real.cos α + Real.cos β * Real.sin α with hY
    fin_cases q
    · rfl
    · show (|Real.cos β * -Real.sin α + Real.sin β * Real.cos α| +
        |-Real.sin β * -Real.sin α + Real.cos β * Real.cos α|) / 2 = _
      rw [show Real.cos β * -Real.sin α + Real.sin β * Real.cos α = -Y by rw [hY]; ring,
        show -Real.sin β * -Real.sin α + Real.cos β * Real.cos α = X by rw [hX]; ring, abs_neg,
        add_comm]
    · show (|Real.cos β * -Real.cos α + Real.sin β * -Real.sin α| +
        |-Real.sin β * -Real.cos α + Real.cos β * -Real.sin α|) / 2 = _
      rw [show Real.cos β * -Real.cos α + Real.sin β * -Real.sin α = -X by rw [hX]; ring,
        show -Real.sin β * -Real.cos α + Real.cos β * -Real.sin α = -Y by rw [hY]; ring, abs_neg,
        abs_neg]
    · show (|Real.cos β * Real.sin α + Real.sin β * -Real.cos α| +
        |-Real.sin β * Real.sin α + Real.cos β * -Real.cos α|) / 2 = _
      rw [show Real.cos β * Real.sin α + Real.sin β * -Real.cos α = Y by rw [hY]; ring,
        show -Real.sin β * Real.sin α + Real.cos β * -Real.cos α = -X by rw [hX]; ring, abs_neg,
        add_comm]
  rw [hw] at h
  have c0 : 0 < Real.cos α := by rw [a1]; positivity
  have eN : Nt a b * Real.cos α = (1 + a * b) * (1 + a * b + |a - b|) /
      ((1 + a ^ 2) * (1 + b ^ 2)) := by
    rw [a1]; unfold Nt; field_simp
  have eq : qt a * Real.cos α = Real.sin α := by
    rw [a1, a2]; unfold qt; field_simp
  have key : ∀ z : ℝ, Nt a b * Real.cos α ≤ z * Real.cos α → Nt a b ≤ z := fun z hz =>
    le_of_mul_le_mul_right hz c0
  rw [← add_sub_assoc, add_sub_cancel_left, ← eN] at h
  unfold SideSep
  fin_cases q
  · left; apply key
    have h : _ ≤ Real.cos α * d.1 + Real.sin α * d.2 := h
    calc _ ≤ _ := h
      _ = _ := by rw [← eq]; ring
  · right; right; left; apply key
    have h : _ ≤ -Real.sin α * d.1 + Real.cos α * d.2 := h
    calc _ ≤ _ := h
      _ = _ := by rw [← eq]; ring
  · right; left; apply key
    have h : _ ≤ -Real.cos α * d.1 + -Real.sin α * d.2 := h
    calc _ ≤ _ := h
      _ = _ := by rw [← eq]; ring
  · right; right; right; apply key
    have h : _ ≤ Real.sin α * d.1 + -Real.cos α * d.2 := h
    calc _ ≤ _ := h
      _ = _ := by rw [← eq]; ring

/-- **Two squares.** A side direction of one of them separates them, at any tilts. -/
theorem sides {W α β : ℝ} (hW : W ^ 2 + 2 * W = 1) (W0 : 0 ≤ W)
    (hα : |Real.sin α| ≤ Real.cos α) (hβ : |Real.sin β| ≤ Real.cos β) {p q : ℝ × ℝ}
    (h : Disjoint (openSquare p α) (openSquare q β)) :
    SideSep (Real.tan (α / 2)) (Real.tan (β / 2)) (q.1 - p.1) (q.2 - p.2) ∨
    SideSep (Real.tan (β / 2)) (Real.tan (α / 2)) (q.1 - p.1) (q.2 - p.2) := by
  by_contra hc
  push Not at hc
  refine Marks.overlap (fun i => ?_) (fun i => ?_) h
  · by_contra h'
    exact hc.1 (sep_of_side hW W0 hα hβ i (not_lt.1 h'))
  · by_contra h'
    exact hc.2 (sep_of_side hW W0 hβ hα i (not_lt.1 h'))

theorem one_le_Nt {W a b : ℝ} (hW : W ^ 2 + 2 * W = 1) (ha : |a| ≤ W) (hb : |b| ≤ W) :
    1 ≤ Nt a b := by
  have W0 := (abs_nonneg a).trans ha
  have d1 := den_pos hW ha
  have d4 : 0 < 1 + b ^ 2 := by positivity
  have hm : |a * b| ≤ W * W := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) W0
  have k1 := abs_le.1 hm
  have a1 := abs_le.1 ha
  have a2 := abs_le.1 hb
  have k2 : b ^ 2 - a ^ 2 - 2 * (a * b) ≤ 2 * W * |a - b| := by
    rcases abs_cases (a - b) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
    · rcases le_total 0 b with g | g
      · nlinarith
      · nlinarith [mul_nonneg (neg_nonneg.2 g) h, sq_nonneg (a + b), sq_nonneg a]
    · rcases le_total 0 a with g | g
      · nlinarith
      · nlinarith [sq_nonneg (a + b), sq_nonneg a]
  unfold Nt
  rw [le_div_iff₀ (mul_pos d1 d4)]
  nlinarith [mul_nonneg (abs_nonneg (a - b)) (by nlinarith : 0 ≤ 1 + a * b - 2 * W),
    sq_nonneg (a * b)]

/-- Two squares side by side in a row: the second is to the right, and the heights are close. -/
theorem SideSep.apart {W a b dx dy : ℝ} (hW : W ^ 2 + 2 * W = 1) (ha : |a| ≤ W) (hb : |b| ≤ W)
    (hx : 0 ≤ dx) (hy : |dy| ≤ W) (h : SideSep a b dx dy) : Apart a b dx dy := by
  have W0 := (abs_nonneg a).trans ha
  have hN := one_le_Nt hW ha hb
  have hq : |qt a| ≤ 1 := by
    have d := den_pos hW ha
    unfold qt
    rw [abs_div, abs_of_pos d, div_le_one d, abs_mul, abs_two, ← sq_abs]
    nlinarith [abs_nonneg a]
  have hq' : |qt a * dy| ≤ W := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans hy
  have hW1 : W < 1 := by nlinarith
  have b1 := abs_le.1 hq'
  have b2 := abs_le.1 (le_of_eq (abs_mul (qt a) dx))
  rw [abs_of_nonneg hx] at b2
  have b3 := abs_le.1 (le_refl |dy|)
  rcases h with h | h | h | h
  · left; linarith
  · linarith
  · right; linarith
  · right; linarith

/-- **A row of a packing.** Squares `σ 0, …, σ m`, from left to right, whose centres have heights
within `√2 - 1` of each other. The centre of square `σ j` is at least `j + 1/2 + w + min 0 (F - q r)`
from the left wall, and at least `j + 1/2 + F / 2`. -/
theorem row_packing {n m : ℕ} {L W : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hW : W ^ 2 + 2 * W = 1) (W0 : 0 ≤ W) (hθ : ∀ i, |Real.sin (θ i)| ≤ Real.cos (θ i))
    {σ : ℕ → Fin n} (hσ : ∀ i < m, σ i ≠ σ (i + 1))
    (hx : ∀ i < m, (p (σ i)).1 ≤ (p (σ (i + 1))).1)
    (hy : ∀ i ≤ m, ∀ j ≤ m, (p (σ i)).2 - (p (σ j)).2 ≤ W) {j : ℕ} (hj : j ≤ m) :
    (∀ r, Climb (fun i => (p (σ i)).2) (fun i => Real.tan (θ (σ i) / 2)) j r →
      Pushed ((p (σ j)).1 - (j + 1 / 2) - wt (Real.tan (θ (σ j) / 2))) (Real.tan (θ (σ j) / 2)) r) ∧
    j + 1 / 2 + Ft (Real.tan (θ (σ j) / 2)) / 2 ≤ (p (σ j)).1 := by
  have ht : ∀ i, |Real.tan (θ (σ i) / 2)| ≤ W := fun i => half_le hW W0 (hθ _)
  have R := row hW (m := m) (x := fun i => (p (σ i)).1) (y := fun i => (p (σ i)).2)
    (t := fun i => Real.tan (θ (σ i) / 2)) (fun i _ => ht i) hy
    (wall_half (hθ _) (P.inside _)).1 (fun i hi => by
      have hd : |(p (σ (i + 1))).2 - (p (σ i)).2| ≤ W :=
        abs_le.2 ⟨by linarith [hy i (by omega) (i + 1) (by omega)], hy (i + 1) (by omega) i (by omega)⟩
      have h0 := sub_nonneg.2 (hx i hi)
      exact (sides hW W0 (hθ _) (hθ _) (P.disjoint _ _ (hσ i hi))).imp
        (fun h => h.apart hW (ht _) (ht _) h0 hd) (fun h => h.apart hW (ht _) (ht _) h0 hd)) j hj
  refine ⟨R, ?_⟩
  have := row_half hW (ht j) le_rfl (R W ⟨W0, fun i hi => ⟨fun _ => hy j hj i (by omega),
    fun _ => hy i (by omega) j hj⟩⟩)
  linarith

/-- `1 / √(1 + q²)`, the cosine of the tilt. -/
def ct (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
/-- `w / cos`. -/
def Bt (t : ℝ) : ℝ := |t| / (1 + |t|)

theorem Bt_eq {W t s : ℝ} (hW : W ^ 2 + 2 * W = 1) (ht : |t| ≤ W)
    (hs : s = 1 ∧ 0 ≤ t ∨ s = -1 ∧ t ≤ 0) : Bt t = s * qt t / 2 - Ft t / 2 := by
  have d := den_pos hW ht
  have d' : 0 < 1 + |t| := by positivity
  have e : |t| = s * t := by
    rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_nonpos h]; ring
  have e2 : (s * t) ^ 2 = t ^ 2 := by rw [← e, sq_abs]
  unfold Bt qt Ft
  rw [e] at d' ⊢
  field_simp
  linear_combination (-1 : ℝ) * e2

/-- **The offset `P`.** With the row rule, `P = U + e q V - B` is at least `e q V - F w`, or at least
`F (1 - w) + q (e V - r)`. Here `v = e V`, and `Y = U - w`. -/
theorem P_rule {W Y t r v : ℝ} (hW : W ^ 2 + 2 * W = 1) (ht : |t| ≤ W) (h : Pushed Y t r) :
    |qt t| * v - Ft t * wt t ≤ Y + wt t + |qt t| * v - Bt t ∨
      Ft t * (1 - wt t) + |qt t| * (v - r) ≤ Y + wt t + |qt t| * v - Bt t := by
  have d := den_pos hW ht
  have d2 : 0 < 1 + |t| := by positivity
  have e : wt t - Bt t = -(Ft t * wt t) := by
    unfold wt Bt Ft
    have := sq_abs t
    have d3 : 0 < 1 - |t| ^ 2 := by rwa [this]
    rw [← this]
    field_simp
    ring
  rcases h with h | h
  · left; linarith
  · right; linarith

/-- **The pair rule.** The side direction of the square with `p` separates it from the square with `o`.
The cells are `k` apart along the direction and `d` across it. The offsets towards each other are
`u`, `v` for the first square and `u'`, `v'` for the second. `s p = |p|`, `s' o = |o|`, and `α`, `α'`
are 1 for a square that moves towards the other and -1 otherwise, though any numbers will do.
The two terms on the left are `α P` and `α' P'` with `P = α u + e q (β v) - B`. -/
theorem pair_rule {W p o k d u v u' v' s s' α α' : ℝ} (hW : W ^ 2 + 2 * W = 1) (hp : |p| ≤ W)
    (ho : |o| ≤ W) (hs : s = 1 ∧ 0 ≤ p ∨ s = -1 ∧ p ≤ 0) (hs' : s' = 1 ∧ 0 ≤ o ∨ s' = -1 ∧ o ≤ 0)
    (h : Nt p o ≤ k - u - u' + qt p * (d - v - v')) :
    (u + qt p * v - α * Bt p) + (u' + qt o * v' - α' * Bt o) ≤
      k - 1 + (d - (α * s + α' * s') / 2) * qt p - (1 - α) / 2 * Ft p - (1 - α') / 2 * Ft o +
        (qt p - qt o) * (α' * s' / 2 - v' - qt o * ct o / 2) - |qt p - qt o| * ct o / 2 := by
  have d1 := den_pos hW hp
  have d2 := den_pos hW ho
  have d4 : 0 < 1 + o ^ 2 := by positivity
  have W0 := (abs_nonneg p).trans hp
  have hm : |p * o| ≤ W * W := by rw [abs_mul]; exact mul_le_mul hp ho (abs_nonneg _) W0
  have hab : 0 < 1 + p * o := by nlinarith [neg_abs_le (p * o)]
  have e : |qt p - qt o| = 2 * |p - o| * (1 + p * o) / ((1 - p ^ 2) * (1 - o ^ 2)) := by
    have : qt p - qt o = 2 * (p - o) * (1 + p * o) / ((1 - p ^ 2) * (1 - o ^ 2)) := by
      unfold qt; field_simp; ring
    rw [this, abs_div, abs_of_pos (mul_pos d1 d2), abs_mul, abs_mul, abs_two, abs_of_pos hab]
  have key : (u + qt p * v - α * Bt p) + (u' + qt o * v' - α' * Bt o) -
      (k - 1 + (d - (α * s + α' * s') / 2) * qt p - (1 - α) / 2 * Ft p - (1 - α') / 2 * Ft o +
        (qt p - qt o) * (α' * s' / 2 - v' - qt o * ct o / 2) - |qt p - qt o| * ct o / 2) =
      Nt p o - (k - u - u' + qt p * (d - v - v')) := by
    have B1 : Bt p = s * qt p / 2 - Ft p / 2 := Bt_eq hW hp hs
    have B2 : Bt o = s' * qt o / 2 - Ft o / 2 := Bt_eq hW ho hs'
    rw [B1, B2, e]
    have N1 : Nt p o = 1 + Ft p / 2 + Ft o / 2 - (qt p - qt o) * (qt o * ct o / 2) * (-1) +
        |p - o| * (1 + p * o) * (1 - o ^ 2) / ((1 - p ^ 2) * (1 - o ^ 2) * (1 + o ^ 2)) := by
      unfold Nt Ft qt ct
      field_simp
      ring
    rw [N1]
    unfold ct
    field_simp
    ring
  linarith
end
end Theory
