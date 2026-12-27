import Theory.SmallTilt
import Theory.Bend

/-!
# The gain from small tilts grows in proportion to `k`

`linear_gain`: for `k ≥ 3` and `0 < e ≤ 1 / (20 k)`, `k² - k - 1` unit squares, each tilted by at most `e`, fit in
side `k - k e² / 27`. The packing: a staircase of upright squares
in two opposite corners, and leaning stacks between them. The stacks near the middle lean less.

The cells are `(c, r)`, column and row. Those with `c + r < a` hold the lower staircase, those with `c + r ≥ a + k` the
upper one, those with `c + r = a` or `a + k - 1` are holes, and the others hold the leaning squares.
-/

namespace Theory

open Sq26 Finset

/-! ## Squares apart in a direction -/

/-- How far a square reaches from its centre in the direction `ψ`. -/
theorem support {p z : Pt} {θ : ℝ} (ψ : ℝ) (hz : z ∈ openSquare p θ) :
    |(z.1 - p.1) * Real.cos ψ + (z.2 - p.2) * Real.sin ψ| <
      (|Real.cos (ψ - θ)| + |Real.sin (ψ - θ)|) / 2 := by
  obtain ⟨h1, h2⟩ := hz
  have e : (z.1 - p.1) * Real.cos ψ + (z.2 - p.2) * Real.sin ψ =
      ucoord p θ z * Real.cos (ψ - θ) + vcoord p θ z * Real.sin (ψ - θ) := by
    simp only [ucoord, vcoord, Real.cos_sub, Real.sin_sub]
    linear_combination (-((z.1 - p.1) * Real.cos ψ + (z.2 - p.2) * Real.sin ψ)) * Real.cos_sq_add_sin_sq θ
  rw [e]
  have h := abs_add_le (ucoord p θ z * Real.cos (ψ - θ)) (vcoord p θ z * Real.sin (ψ - θ))
  rw [abs_mul, abs_mul] at h
  have w := one_le_width (ψ - θ)
  have c0 := abs_nonneg (Real.cos (ψ - θ))
  have s0 := abs_nonneg (Real.sin (ψ - θ))
  rcases c0.eq_or_lt with h0 | h0
  · rw [← h0] at h w ⊢
    nlinarith
  · nlinarith [mul_pos h0 (sub_pos.2 h1), mul_nonneg s0 (sub_pos.2 h2).le]

theorem disjoint_of_gap {p q : Pt} {α β : ℝ} (ψ : ℝ)
    (h : (|Real.cos (ψ - α)| + |Real.sin (ψ - α)|) / 2 + (|Real.cos (ψ - β)| + |Real.sin (ψ - β)|) / 2 ≤
      (q.1 - p.1) * Real.cos ψ + (q.2 - p.2) * Real.sin ψ) : Disjoint (openSquare p α) (openSquare q β) :=
  Set.disjoint_left.2 fun z h1 h2 => by
    have a := (abs_lt.1 (support ψ h1)).2
    have b := (abs_lt.1 (support ψ h2)).1
    linarith

theorem width_le (x : ℝ) : |Real.cos x| + |Real.sin x| ≤ 1 + |x| :=
  add_le_add (Real.abs_cos_le_one x) Real.abs_sin_le_abs

theorem width_le' (x : ℝ) : |Real.cos x| + |Real.sin x| ≤ 3 / 2 := by
  have h := Real.cos_sq_add_sin_sq x
  rw [← sq_abs (Real.cos x), ← sq_abs (Real.sin x)] at h
  nlinarith [sq_nonneg (|Real.cos x| - |Real.sin x|)]

/-- Two leaning squares, separated along the lower edge of one of them. -/
theorem lean_across {p q : Pt} {t t' u : ℝ} (hu : u = t ∨ u = t')
    (h : 1 + |t - t'| / 2 ≤ (q.1 - p.1) * Real.cos u - (q.2 - p.2) * Real.sin u) :
    Disjoint (openSquare p (-t)) (openSquare q (-t')) := by
  refine disjoint_of_gap (-u) ?_
  have w1 := width_le (-u - -t)
  have w2 := width_le (-u - -t')
  have e : |-u - -t| + |-u - -t'| = |t - t'| := by
    rcases hu with rfl | rfl
    · rw [show -u - -u = 0 by ring, abs_zero, zero_add, abs_sub_comm]; congr 1; ring
    · rw [show -u - -u = 0 by ring, abs_zero, add_zero]; congr 1; ring
  rw [Real.cos_neg, Real.sin_neg]
  linarith

/-- The same along the left edge. -/
theorem lean_up {p q : Pt} {t t' u : ℝ} (hu : u = t ∨ u = t')
    (h : 1 + |t - t'| / 2 ≤ (q.1 - p.1) * Real.sin u + (q.2 - p.2) * Real.cos u) :
    Disjoint (openSquare p (-t)) (openSquare q (-t')) := by
  refine disjoint_of_gap (Real.pi / 2 - u) ?_
  have w1 := width_le (u - t)
  have w2 := width_le (u - t')
  have e : |u - t| + |u - t'| = |t - t'| := by
    rcases hu with rfl | rfl
    · rw [sub_self, abs_zero, zero_add]
    · rw [sub_self, abs_zero, add_zero, abs_sub_comm]
  rw [show Real.pi / 2 - u - -t = Real.pi / 2 - (u - t) by ring,
    show Real.pi / 2 - u - -t' = Real.pi / 2 - (u - t') by ring, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  linarith

/-- An upright square to the lower left of a leaning one, below the line of its lower edge. -/
theorem lean_over {p q : Pt} {t : ℝ} (s0 : 0 ≤ Real.sin t) (c0 : 0 ≤ Real.cos t)
    (h : (1 + Real.sin t + Real.cos t) / 2 ≤ (q.1 - p.1) * Real.sin t + (q.2 - p.2) * Real.cos t) :
    Disjoint (openSquare p 0) (openSquare q (-t)) ∧ Disjoint (openSquare p (-t)) (openSquare q 0) := by
  constructor <;> refine disjoint_of_gap (Real.pi / 2 - t) ?_ <;>
    rw [show Real.pi / 2 - t - -t = Real.pi / 2 by ring, sub_zero, Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, abs_zero, abs_one, abs_of_nonneg s0,
      abs_of_nonneg c0] <;> linarith

/-- Squares are apart if their centres are 3/2 apart in one coordinate. -/
theorem far_apart {p q : Pt} {α β : ℝ} (h : 3 / 2 ≤ |q.1 - p.1| ∨ 3 / 2 ≤ |q.2 - p.2|) :
    Disjoint (openSquare p α) (openSquare q β) := by
  have key : ∀ {p q : Pt} {α β : ℝ}, 3 / 2 ≤ q.1 - p.1 ∨ 3 / 2 ≤ q.2 - p.2 →
      Disjoint (openSquare p α) (openSquare q β) := fun {p q α β} h => by
    rcases h with h | h
    · refine disjoint_of_gap 0 ?_
      rw [Real.cos_zero, Real.sin_zero]
      linarith [width_le' (0 - α), width_le' (0 - β)]
    · refine disjoint_of_gap (Real.pi / 2) ?_
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      linarith [width_le' (Real.pi / 2 - α), width_le' (Real.pi / 2 - β)]
  rcases h with h | h <;> rcases le_abs.1 h with h | h
  · exact key (.inl h)
  · exact (key (.inl (by linarith))).symm
  · exact key (.inr h)
  · exact (key (.inr (by linarith))).symm

/-- Upright squares are apart if their centres are 1 apart in one coordinate. -/
theorem upright_apart {p q : Pt} (h : 1 ≤ |q.1 - p.1| ∨ 1 ≤ |q.2 - p.2|) :
    Disjoint (openSquare p 0) (openSquare q 0) := by
  have key : ∀ {p q : Pt}, 1 ≤ q.1 - p.1 ∨ 1 ≤ q.2 - p.2 → Disjoint (openSquare p 0) (openSquare q 0) :=
    fun {p q} h => by
      rcases h with h | h
      · refine disjoint_of_gap 0 ?_
        simp only [sub_zero, Real.cos_zero, Real.sin_zero, abs_one, abs_zero]; linarith
      · refine disjoint_of_gap (Real.pi / 2) ?_
        simp only [sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two, abs_one, abs_zero]; linarith
  rcases h with h | h <;> rcases le_abs.1 h with h | h
  · exact key (.inl h)
  · exact (key (.inl (by linarith))).symm
  · exact key (.inr h)
  · exact (key (.inr (by linarith))).symm

/-- A square whose reach stays inside the box. -/
theorem box_of_reach {p : Pt} {t S : ℝ} (s0 : 0 ≤ Real.sin t) (c0 : 0 ≤ Real.cos t)
    (h1 : (Real.cos t + Real.sin t) / 2 ≤ p.1 ∧ p.1 ≤ S - (Real.cos t + Real.sin t) / 2)
    (h2 : (Real.cos t + Real.sin t) / 2 ≤ p.2 ∧ p.2 ≤ S - (Real.cos t + Real.sin t) / 2) :
    openSquare p (-t) ⊆ rect 0 S 0 S := fun z hz => by
  have a := abs_lt.1 (support 0 hz)
  have b := abs_lt.1 (support (Real.pi / 2) hz)
  rw [show (0 : ℝ) - -t = t by ring, abs_of_nonneg s0, abs_of_nonneg c0, Real.cos_zero, Real.sin_zero] at a
  rw [show Real.pi / 2 - -t = Real.pi / 2 - (-t) by ring, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.cos_neg, Real.sin_neg, abs_neg, abs_of_nonneg s0, abs_of_nonneg c0, Real.cos_pi_div_two,
    Real.sin_pi_div_two] at b
  exact ⟨⟨by linarith [a.1], by linarith [a.2]⟩, by linarith [b.1], by linarith [b.2]⟩

/-! ## The packing from the moves across -/

/-- Cell `(c, r)` holds a leaning square. -/
def Slanted (k a c r : ℕ) : Prop := (c < k ∧ r < k) ∧ a < c + r ∧ c + r + 1 < a + k

/-- What the packing needs: tilts `t c` of the columns, and moves `φ c r` across for the leaning squares. The last two
rules say that the hanging stacks and the standing ones clear the staircases. -/
structure Moves (k a : ℕ) (e d : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℕ → ℝ) : Prop where
  tilt : ∀ c, 7 / 8 * e ≤ t c ∧ t c ≤ e
  turn : ∀ c, |t c - t (c + 1)| ≤ e / 8
  small : ∀ c r, Slanted k a c r → |φ c r| ≤ 3 / 100
  same : ∀ c r, Slanted k a c r → Slanted k a (c + 1) r →
    φ c r + |t c - t (c + 1)| / 2 + 2 * e ^ 2 ≤ φ (c + 1) r
  down : ∀ c r, Slanted k a c (r + 1) → Slanted k a (c + 1) r →
    φ c (r + 1) + |t c - t (c + 1)| / 2 + 2 * e ^ 2 - max (t c) (t (c + 1)) ≤ φ (c + 1) r
  left : ∀ r, Slanted k a 0 r → e / 2 ≤ φ 0 r
  right : ∀ c r, c + 1 = k → Slanted k a c r → φ c r ≤ -d - e / 2
  top : ∀ c < a, d + (k - 2 - a + c) * (1 - Real.cos (t c)) ≤ φ c (k - 1) * Real.sin (t c)
  bottom : ∀ c, a < c → c < k →
    (a + k - 2 - c) * (1 - Real.cos (t c)) + d * (Real.sin (t c) + Real.cos (t c)) ≤ -(φ c 0) * Real.sin (t c)

noncomputable section Packing

variable (k a : ℕ) (d : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℕ → ℝ)

/-- The height of the lower edges of stack `c`, seen along the stack. -/
def foot (c : ℕ) : ℝ :=
  if c < a then φ c (k - 1) * Real.sin (t c) - Real.cos (t c) * (d + (Real.cos (t c) + Real.sin (t c) - 1) / 2) -
      (k - 1) * (1 - Real.cos (t c))
  else if c = a then φ a 1 * Real.sin (t c) - (1 - Real.cos (t c))
  else φ c 0 * Real.sin (t c) + Real.cos (t c) * ((Real.cos (t c) + Real.sin (t c) - 1) / 2)

/-- The move up of a leaning square. -/
def moveUp (c r : ℕ) : ℝ :=
  (foot k a d t φ c + r * (1 - Real.cos (t c)) - φ c r * Real.sin (t c)) / Real.cos (t c)

/-- The centre of the square in cell `(c, r)`. -/
def centreAt (x : ℕ × ℕ) : Pt :=
  if x.1 + x.2 < a then (x.1 + 1 / 2, x.2 + 1 / 2)
  else if a + k ≤ x.1 + x.2 then (x.1 + 1 / 2 - d, x.2 + 1 / 2 - d)
  else (x.1 + 1 / 2 + φ x.1 x.2, x.2 + 1 / 2 + moveUp k a d t φ x.1 x.2)

/-- The angle of the square in cell `(c, r)`. -/
def angleAt (x : ℕ × ℕ) : ℝ := if x.1 + x.2 < a then 0 else if a + k ≤ x.1 + x.2 then 0 else -t x.1

/-- The cells without the holes. -/
def filled : Finset (ℕ × ℕ) := (range k ×ˢ range k).filter fun x => x.1 + x.2 ≠ a ∧ x.1 + x.2 + 1 ≠ a + k

end Packing

section Proof

variable {k a : ℕ} {e d : ℝ} {t : ℕ → ℝ} {φ : ℕ → ℕ → ℝ}

/-- Numbers for the tilt of one column. -/
theorem Moves.trig (M : Moves k a e d t φ) (e0 : 0 < e) (e1 : e ≤ 1 / 60) (c : ℕ) :
    (87 / 100 * e ≤ Real.sin (t c) ∧ Real.sin (t c) ≤ e) ∧ 1 - e ^ 2 / 2 ≤ Real.cos (t c) ∧ Real.cos (t c) ≤ 1 ∧
      1 ≤ Real.cos (t c) + Real.sin (t c) := by
  obtain ⟨h1, h2⟩ := M.tilt c
  have t0 : 0 < t c := by linarith
  have h3 := Real.sin_gt_sub_cube t0
  have h4 : t c ^ 3 ≤ e ^ 3 := pow_le_pow_left₀ t0.le h2 3
  have h5 := Real.one_sub_sq_div_two_le_cos (x := t c)
  have h6 : t c ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ t0.le h2 2
  have h7 : e ^ 2 ≤ e / 60 := by nlinarith
  have h8 : e ^ 3 ≤ e / 3600 := by nlinarith
  exact ⟨⟨by linarith, (Real.sin_le t0.le).trans h2⟩, by linarith, Real.cos_le_one _, by linarith⟩

/-- Along a stack, the lower edges climb evenly. -/
theorem lift_mul (hc : ∀ c, Real.cos (t c) ≠ 0) (c r : ℕ) :
    φ c r * Real.sin (t c) + moveUp k a d t φ c r * Real.cos (t c) = foot k a d t φ c + r * (1 - Real.cos (t c)) := by
  unfold moveUp
  rw [div_mul_cancel₀ _ (hc c)]; ring

/-- The moves up: about `-e/2` for the hanging stacks, 0 for the middle one, `e/2` for the standing ones. -/
theorem Moves.lift_range (M : Moves k a e d t φ) (e0 : 0 < e) (hk : k * e ≤ 1 / 20) (h3 : 3 ≤ k) (d0 : 0 ≤ d)
    (d1 : d ≤ e / 500) (ha : 1 ≤ a) (hak : a + 1 < k) {c r : ℕ} (h : Slanted k a c r) :
    (c < a → -(3 / 5 * e) ≤ moveUp k a d t φ c r ∧ moveUp k a d t φ c r ≤ -(9 / 25 * e)) ∧
      (c = a → |moveUp k a d t φ c r| ≤ 9 / 100 * e) ∧
      (a < c → 9 / 25 * e ≤ moveUp k a d t φ c r ∧ moveUp k a d t φ c r ≤ 3 / 5 * e) := by
  have K : (3 : ℝ) ≤ k := by exact_mod_cast h3
  have e1 : e ≤ 1 / 60 := by nlinarith
  obtain ⟨⟨s1, s2⟩, c1, c2, c3⟩ := M.trig e0 e1 c
  have hC : 0 < Real.cos (t c) := by nlinarith
  have ee : e ^ 2 ≤ e / 60 := by nlinarith
  have hr : (r : ℝ) + 1 ≤ k := by exact_mod_cast h.1.2
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ku : k * (1 - Real.cos (t c)) ≤ e / 40 := by nlinarith
  have ru0 : 0 ≤ r * (1 - Real.cos (t c)) := mul_nonneg r0 (by linarith)
  have ru1 : (r + 1) * (1 - Real.cos (t c)) ≤ k * (1 - Real.cos (t c)) := mul_le_mul_of_nonneg_right hr (by linarith)
  have dφ : ∀ r', Slanted k a c r' → |(φ c r' - φ c r) * Real.sin (t c)| ≤ 6 / 100 * e := fun r' h' => by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sin (t c))]
    refine mul_le_mul ?_ s2 (by linarith) (by norm_num)
    have := abs_sub (φ c r') (φ c r)
    linarith [M.small c r h, M.small c r' h']
  have q1 : Real.cos (t c) * ((Real.cos (t c) + Real.sin (t c) - 1) / 2) ≤ (Real.cos (t c) + Real.sin (t c) - 1) / 2 :=
    mul_le_of_le_one_left (by linarith) c2
  have q2 : (99 / 100 : ℝ) * ((Real.cos (t c) + Real.sin (t c) - 1) / 2) ≤
      Real.cos (t c) * ((Real.cos (t c) + Real.sin (t c) - 1) / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have q3 : Real.cos (t c) * d ≤ d := mul_le_of_le_one_left d0 c2
  have q4 : 0 ≤ Real.cos (t c) * d := mul_nonneg hC.le d0
  have eC : (99 / 100 : ℝ) * e ≤ Real.cos (t c) * e := mul_le_mul_of_nonneg_right (by linarith) e0.le
  have eC' : Real.cos (t c) * e ≤ e := mul_le_of_le_one_left e0.le c2
  obtain ⟨⟨hc, _⟩, h1, h2⟩ := h
  refine ⟨fun hca => ?_, fun hca => ?_, fun hca => ?_⟩
  · have D := abs_le.1 (dφ (k - 1) ⟨⟨hc, by omega⟩, by omega, by omega⟩)
    unfold moveUp foot
    rw [ite_eq_left hca, le_div_iff₀ hC, div_le_iff₀ hC]
    constructor <;> linarith [D.1, D.2]
  · have D := abs_le.1 (dφ 1 ⟨⟨hc, by omega⟩, by omega, by omega⟩)
    have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have r2 := mul_nonneg (sub_nonneg.2 r1) (by linarith : 0 ≤ 1 - Real.cos (t c))
    subst hca
    unfold moveUp foot
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, abs_le, le_div_iff₀ hC, div_le_iff₀ hC]
    constructor <;> linarith [D.1, D.2]
  · have D := abs_le.1 (dφ 0 ⟨⟨hc, by omega⟩, by omega, by omega⟩)
    unfold moveUp foot
    rw [ite_eq_right (by omega), ite_eq_right (by omega), le_div_iff₀ hC, div_le_iff₀ hC]
    constructor <;> linarith [D.1, D.2]

/-- Three estimates for neighbouring stacks. `X` and `w` are the differences of the moves across and up. -/
theorem same_row {δ X C w s : ℝ} (δ0 : 0 ≤ δ) (e0 : 0 < e) (e1 : e ≤ 1 / 60) (hX : δ + 2 * e ^ 2 ≤ X)
    (hC : 1 - e ^ 2 / 2 ≤ C) (s0 : 0 ≤ s) (s1 : s ≤ e) (hw : w ≤ 7 / 10 * e) (δ1 : δ ≤ e / 16) :
    1 + δ ≤ (1 + X) * C - w * s := by
  have ee : e ^ 2 ≤ e / 60 := by nlinarith
  have h1 : (1 + δ + 2 * e ^ 2) * (1 - e ^ 2 / 2) ≤ (1 + X) * C :=
    mul_le_mul (by linarith) hC (by nlinarith) (by nlinarith)
  have h2 : w * s ≤ 7 / 10 * e * s := mul_le_mul_of_nonneg_right hw s0
  have h3 : 7 / 10 * e * s ≤ 7 / 10 * e * e := mul_le_mul_of_nonneg_left s1 (by linarith)
  have h4 : δ * e ^ 2 ≤ e / 16 * e ^ 2 := mul_le_mul_of_nonneg_right δ1 (sq_nonneg e)
  have h5 : e * e ^ 2 ≤ 1 / 60 * e ^ 2 := mul_le_mul_of_nonneg_right e1 (sq_nonneg e)
  have h6 : e ^ 2 * e ^ 2 ≤ 1 / 60 * e ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e)
  nlinarith

theorem row_below {δ X C w s u : ℝ} (δ0 : 0 ≤ δ) (e0 : 0 < e) (e1 : e ≤ 1 / 60) (hX : δ + 2 * e ^ 2 - u ≤ X)
    (hC : 1 - e ^ 2 / 2 ≤ C) (u0 : 0 ≤ u) (u1 : u ≤ e) (s0 : 0 ≤ s) (s1 : s ≤ e) (hs : u - u ^ 3 / 6 ≤ s)
    (hw : w ≤ 7 / 10 * e) (δ1 : δ ≤ e / 16) : 1 + δ ≤ (1 + X) * C - (-1 + w) * s := by
  have ee : e ^ 2 ≤ e / 60 := by nlinarith
  have h1 : (1 + δ + 2 * e ^ 2 - u) * (1 - e ^ 2 / 2) ≤ (1 + X) * C :=
    mul_le_mul (by linarith) hC (by nlinarith) (by nlinarith)
  have h2 : w * s ≤ 7 / 10 * e * s := mul_le_mul_of_nonneg_right hw s0
  have h3 : 7 / 10 * e * s ≤ 7 / 10 * e * e := mul_le_mul_of_nonneg_left s1 (by linarith)
  have h4 : δ * e ^ 2 ≤ e / 16 * e ^ 2 := mul_le_mul_of_nonneg_right δ1 (sq_nonneg e)
  have h5 : e * e ^ 2 ≤ 1 / 60 * e ^ 2 := mul_le_mul_of_nonneg_right e1 (sq_nonneg e)
  have h6 : e ^ 2 * e ^ 2 ≤ 1 / 60 * e ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e)
  have h7 : u ^ 3 ≤ e ^ 3 := pow_le_pow_left₀ u0 u1 3
  have h8 : 0 ≤ u * e ^ 2 := mul_nonneg u0 (sq_nonneg e)
  nlinarith

theorem row_above {δ X C w s : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 60) (hX : -(6 / 100) ≤ X)
    (hC : 1 - e ^ 2 / 2 ≤ C) (s1 : 87 / 100 * e ≤ s) (hw : -(1 / 4 * e) ≤ w) (δ1 : δ ≤ e / 16) :
    1 + δ ≤ (1 + X) * s + (1 + w) * C := by
  have ee : e ^ 2 ≤ e / 60 := by nlinarith
  have h1 : 94 / 100 * (87 / 100 * e) ≤ (1 + X) * s := mul_le_mul (by linarith) s1 (by linarith) (by linarith)
  have h2 : (1 - 1 / 4 * e) * (1 - e ^ 2 / 2) ≤ (1 + w) * C :=
    mul_le_mul (by linarith) hC (by linarith) (by linarith)
  have h3 : 0 ≤ e * e ^ 2 := by positivity
  nlinarith

/-- Two leaning squares do not overlap. -/
theorem Moves.lean_lean (M : Moves k a e d t φ) (e0 : 0 < e) (hk : k * e ≤ 1 / 20) (h3 : 3 ≤ k) (d0 : 0 ≤ d)
    (d1 : d ≤ e / 500) (ha : 1 ≤ a) (hak : a + 1 < k) {c r c' r' : ℕ} (h : Slanted k a c r) (h' : Slanted k a c' r')
    (hc : c' = c ∧ r' = r + 1 ∨ c' = c + 1 ∧ (r' = r ∨ r' + 1 = r ∨ r' = r + 1)) :
    Disjoint (openSquare (c + 1 / 2 + φ c r, r + 1 / 2 + moveUp k a d t φ c r) (-t c))
      (openSquare (c' + 1 / 2 + φ c' r', r' + 1 / 2 + moveUp k a d t φ c' r') (-t c')) := by
  have K : (3 : ℝ) ≤ k := by exact_mod_cast h3
  have e1 : e ≤ 1 / 60 := by nlinarith
  have ee : e ^ 2 ≤ e / 60 := by nlinarith
  have hcos : ∀ c, Real.cos (t c) ≠ 0 := fun c => by
    have := (M.trig e0 e1 c).2.1
    exact ne_of_gt (by linarith)
  obtain ⟨⟨s1, s2⟩, c1, c2, c3⟩ := M.trig e0 e1 c
  have R := M.lift_range e0 hk h3 d0 d1 ha hak h
  have R' := M.lift_range e0 hk h3 d0 d1 ha hak h'
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, hr⟩
  · refine lean_up (.inl rfl) ?_
    have a1 := lift_mul (k := k) (a := a) (d := d) (φ := φ) hcos c' r
    have a2 := lift_mul (k := k) (a := a) (d := d) (φ := φ) hcos c' (r + 1)
    rw [sub_self, abs_zero]
    dsimp only
    push_cast at a2 ⊢
    linarith
  have dv : -(1 / 4 * e) ≤ moveUp k a d t φ (c + 1) r' - moveUp k a d t φ c r ∧
      moveUp k a d t φ (c + 1) r' - moveUp k a d t φ c r ≤ 7 / 10 * e := by
    rcases lt_trichotomy c a with g | g | g
    · have x := R.1 g
      rcases (Nat.succ_le_of_lt g).lt_or_eq with g' | g'
      · have y := R'.1 g'
        constructor <;> linarith [x.1, x.2, y.1, y.2]
      · have y := abs_le.1 (R'.2.1 g')
        constructor <;> linarith [x.1, x.2, y.1, y.2]
    · have x := abs_le.1 (R.2.1 g)
      have y := R'.2.2 (by omega)
      constructor <;> linarith [x.1, x.2, y.1, y.2]
    · have x := R.2.2 g
      have y := R'.2.2 (by omega)
      constructor <;> linarith [x.1, x.2, y.1, y.2]
  have T := M.turn c
  have T0 := abs_nonneg (t c - t (c + 1))
  rcases hr with rfl | rfl | rfl
  · refine lean_across (.inl rfl) ?_
    have := same_row (X := φ (c + 1) r' - φ c r') (w := moveUp k a d t φ (c + 1) r' - moveUp k a d t φ c r')
      (by linarith : 0 ≤ |t c - t (c + 1)| / 2) e0 e1 (by linarith [M.same c r' h h']) c1 (by linarith) s2 dv.2
      (by linarith)
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  · have hu : max (t c) (t (c + 1)) = t c ∨ max (t c) (t (c + 1)) = t (c + 1) := max_choice _ _
    refine lean_across hu ?_
    have D := M.down c r' h h'
    set u := max (t c) (t (c + 1))
    have u1 : u ≤ e := max_le (M.tilt c).2 (M.tilt (c + 1)).2
    have u0 : 0 < u := by linarith [(M.tilt c).1, le_max_left (t c) (t (c + 1))]
    have tu : 1 - e ^ 2 / 2 ≤ Real.cos u ∧ 0 ≤ Real.sin u := by
      rcases hu with h | h <;> rw [h]
      · exact ⟨c1, by linarith⟩
      · obtain ⟨⟨z1, _⟩, z3, _⟩ := M.trig e0 e1 (c + 1)
        exact ⟨z3, by linarith⟩
    have := row_below (X := φ (c + 1) r' - φ c (r' + 1))
      (w := moveUp k a d t φ (c + 1) r' - moveUp k a d t φ c (r' + 1))
      (by linarith : 0 ≤ |t c - t (c + 1)| / 2) e0 e1 (by linarith) tu.1 u0.le u1 tu.2
      ((Real.sin_le u0.le).trans u1) (Real.sin_gt_sub_cube u0).le dv.2 (by linarith)
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  · refine lean_up (.inl rfl) ?_
    have f1 := abs_le.1 (M.small _ _ h)
    have f2 := abs_le.1 (M.small _ _ h')
    have := row_above (X := φ (c + 1) (r + 1) - φ c r)
      (w := moveUp k a d t φ (c + 1) (r + 1) - moveUp k a d t φ c r) (δ := |t c - t (c + 1)| / 2) e0 e1
      (by linarith [f1.2, f2.1]) c1 s1 dv.1 (by linarith)
    refine this.trans (le_of_eq ?_)
    push_cast; ring

/-- A leaning square clears the staircases. `c + r` is `a + 1` next to the lower one, `a + k - 2` next to the upper. -/
theorem Moves.clear (M : Moves k a e d t φ) (e0 : 0 < e) (hk : k * e ≤ 1 / 20) (h3 : 3 ≤ k) (d0 : 0 ≤ d)
    (d1 : d ≤ e / 500) (ha : 1 ≤ a) (hak : a + 1 < k) {c r : ℕ} (h : Slanted k a c r) :
    (1 ≤ r → c + r = a + 1 → (1 - Real.sin (t c) - Real.cos (t c)) / 2 ≤
      φ c r * Real.sin (t c) + moveUp k a d t φ c r * Real.cos (t c)) ∧
    (r + 1 < k → c + r + 2 = a + k → φ c r * Real.sin (t c) + moveUp k a d t φ c r * Real.cos (t c) ≤
      (Real.sin (t c) + Real.cos (t c) - 1) / 2 - d * (Real.sin (t c) + Real.cos (t c))) := by
  have K : (3 : ℝ) ≤ k := by exact_mod_cast h3
  have e1 : e ≤ 1 / 60 := by nlinarith
  have ee : e ^ 2 ≤ e / 60 := by nlinarith
  obtain ⟨⟨s1, s2⟩, c1, c2, c3⟩ := M.trig e0 e1 c
  have hcos : ∀ c, Real.cos (t c) ≠ 0 := fun c => by
    have := (M.trig e0 e1 c).2.1
    exact ne_of_gt (by linarith)
  have hC : 0 ≤ Real.cos (t c) := by linarith
  have q0 : 0 ≤ (Real.cos (t c) + Real.sin (t c) - 1) / 2 := by linarith
  have q1 : Real.cos (t c) * ((Real.cos (t c) + Real.sin (t c) - 1) / 2) ≤ (Real.cos (t c) + Real.sin (t c) - 1) / 2 :=
    mul_le_of_le_one_left q0 c2
  have q3 : Real.cos (t c) * d ≤ d := mul_le_of_le_one_left d0 c2
  have ku : k * (1 - Real.cos (t c)) ≤ e / 40 := by nlinarith
  have ku0 : 0 ≤ k * (1 - Real.cos (t c)) := mul_nonneg (by linarith) (by linarith)
  have mid : ∀ r', Slanted k a c r' → |φ c r' * Real.sin (t c)| ≤ 3 / 100 * e := fun r' h' => by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sin (t c))]
    exact mul_le_mul (M.small c r' h') s2 (by linarith) (by norm_num)
  rw [lift_mul hcos]
  obtain ⟨⟨hc, _⟩, h1, h2⟩ := h
  refine ⟨fun hr hcr => ?_, fun hr hcr => ?_⟩
  · have er : (r : ℝ) = a + 1 - c := by rw [eq_sub_iff_add_eq]; exact_mod_cast (by omega : r + c = a + 1)
    rw [er]
    unfold foot
    rcases lt_trichotomy c a with g | g | g
    · have := M.top c g
      rw [ite_eq_left g]
      linarith
    · have := abs_le.1 (mid 1 ⟨⟨hc, by omega⟩, by omega, by omega⟩)
      subst g
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      linarith [this.1]
    · omega
  · have er : (r : ℝ) = a + k - 2 - c := by
      have : (r : ℝ) + c + 2 = a + k := by exact_mod_cast (by omega : r + c + 2 = a + k)
      linarith
    rw [er]
    unfold foot
    rcases lt_trichotomy c a with g | g | g
    · omega
    · have := abs_le.1 (mid 1 ⟨⟨hc, by omega⟩, by omega, by omega⟩)
      subst g
      rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      have h5 : d * (Real.sin (t c) + Real.cos (t c)) ≤ d * 2 := mul_le_mul_of_nonneg_left (by linarith) d0
      linarith [this.2]
    · have := M.bottom c g hc
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      linarith

/-- All squares of the packing are pairwise disjoint. -/
theorem Moves.disjoint (M : Moves k a e d t φ) (e0 : 0 < e) (hk : k * e ≤ 1 / 20) (h3 : 3 ≤ k) (d0 : 0 ≤ d)
    (d1 : d ≤ e / 500) (ha : 1 ≤ a) (hak : a + 1 < k) {x x' : ℕ × ℕ} (hx : x ∈ filled k a) (hx' : x' ∈ filled k a)
    (ord : x.1 < x'.1 ∨ x.1 = x'.1 ∧ x.2 < x'.2) :
    Disjoint (openSquare (centreAt k a d t φ x) (angleAt k a t x))
      (openSquare (centreAt k a d t φ x') (angleAt k a t x')) := by
  have K : (3 : ℝ) ≤ k := by exact_mod_cast h3
  have e1 : e ≤ 1 / 60 := by nlinarith
  obtain ⟨c, r⟩ := x
  obtain ⟨c', r'⟩ := x'
  simp only [filled, mem_filter, mem_product, mem_range] at hx hx' ord
  -- every centre is near the centre of its cell
  have near : ∀ c r : ℕ, ((c < k ∧ r < k) ∧ c + r ≠ a ∧ c + r + 1 ≠ a + k) →
      |(centreAt k a d t φ (c, r)).1 - (c + 1 / 2)| ≤ 1 / 30 ∧
        |(centreAt k a d t φ (c, r)).2 - (r + 1 / 2)| ≤ 1 / 30 := fun c r h => by
    unfold centreAt
    dsimp only
    split_ifs with g1 g2
    · simp only [sub_self, abs_zero]; norm_num
    · dsimp only
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    · have S : Slanted k a c r := ⟨h.1, by omega, by omega⟩
      have R := M.lift_range e0 hk h3 d0 d1 ha hak S
      have F := M.small c r S
      dsimp only
      rw [add_sub_cancel_left, add_sub_cancel_left]
      refine ⟨by linarith, ?_⟩
      rw [abs_le]
      rcases lt_trichotomy c a with g | g | g
      · have := R.1 g; constructor <;> linarith [this.1, this.2]
      · have := abs_le.1 (R.2.1 g); constructor <;> linarith [this.1, this.2]
      · have := R.2.2 g; constructor <;> linarith [this.1, this.2]
  obtain ⟨n1, n2⟩ := near c r hx
  obtain ⟨n1', n2'⟩ := near c' r' hx'
  rw [abs_le] at n1 n2 n1' n2'
  by_cases f1 : c + 2 ≤ c'
  · have : (c : ℝ) + 2 ≤ c' := by exact_mod_cast f1
    exact far_apart (.inl ((by linarith [n1.2, n1'.1] : (3 : ℝ) / 2 ≤ _).trans (le_abs_self _)))
  by_cases f2 : r + 2 ≤ r'
  · have : (r : ℝ) + 2 ≤ r' := by exact_mod_cast f2
    exact far_apart (.inr ((by linarith [n2.2, n2'.1] : (3 : ℝ) / 2 ≤ _).trans (le_abs_self _)))
  by_cases f3 : r' + 2 ≤ r
  · have : (r' : ℝ) + 2 ≤ r := by exact_mod_cast f3
    exact far_apart (.inr ((by linarith [n2.1, n2'.2] : (3 : ℝ) / 2 ≤ _).trans (neg_le_abs _)))
  clear n1 n2 n1' n2' near
  have grid : 1 ≤ |(c' : ℝ) - c| ∨ 1 ≤ |(r' : ℝ) - r| := by
    rcases ord with o | ⟨_, o⟩
    · have : (c : ℝ) + 1 ≤ c' := by exact_mod_cast o
      exact .inl ((by linarith : (1 : ℝ) ≤ _).trans (le_abs_self _))
    · have : (r : ℝ) + 1 ≤ r' := by exact_mod_cast o
      exact .inr ((by linarith : (1 : ℝ) ≤ _).trans (le_abs_self _))
  have diag : c' = c + 1 → r' = r + 1 → (c' : ℝ) = c + 1 ∧ (r' : ℝ) = r + 1 := fun h1 h2 =>
    ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  by_cases l1 : c + r < a
  · by_cases l2 : c' + r' < a
    · simp only [centreAt, angleAt, l1, l2, ite_true]
      refine upright_apart ?_
      dsimp only
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]; exact grid
    have g1 : c' = c + 1 := by omega
    have g2 : r' = r + 1 := by omega
    have g3 : ¬ a + k ≤ c' + r' := by omega
    simp only [centreAt, angleAt, l1, l2, g3, ite_true, ite_false]
    obtain ⟨v1, v2⟩ := diag g1 g2
    have S : Slanted k a c' r' := ⟨hx'.1, by omega, by omega⟩
    obtain ⟨⟨s1, s2⟩, c1, c2, c3⟩ := M.trig e0 e1 c'
    have := (M.clear e0 hk h3 d0 d1 ha hak S).1 (by omega) (by omega)
    refine (lean_over (by linarith) (by nlinarith) ?_).1
    dsimp only
    rw [v1, v2]
    linarith
  by_cases l2 : c' + r' < a
  · omega
  by_cases m1 : a + k ≤ c + r
  · have m2 : a + k ≤ c' + r' := by omega
    simp only [centreAt, angleAt, l1, l2, m1, m2, ite_true, ite_false]
    refine upright_apart ?_
    dsimp only
    rw [show (c' : ℝ) + 1 / 2 - d - (c + 1 / 2 - d) = c' - c by ring,
      show (r' : ℝ) + 1 / 2 - d - (r + 1 / 2 - d) = r' - r by ring]
    exact grid
  have S : Slanted k a c r := ⟨hx.1, by omega, by omega⟩
  by_cases m2 : a + k ≤ c' + r'
  · have g1 : c' = c + 1 := by omega
    have g2 : r' = r + 1 := by omega
    simp only [centreAt, angleAt, l1, l2, m1, m2, ite_true, ite_false]
    obtain ⟨v1, v2⟩ := diag g1 g2
    obtain ⟨⟨s1, s2⟩, c1, c2, c3⟩ := M.trig e0 e1 c
    have := (M.clear e0 hk h3 d0 d1 ha hak S).2 (by omega) (by omega)
    refine (lean_over (by linarith) (by nlinarith) ?_).2
    dsimp only
    rw [v1, v2]
    linarith
  simp only [centreAt, angleAt, l1, l2, m1, m2, ite_false]
  exact M.lean_lean e0 hk h3 d0 d1 ha hak S ⟨hx'.1, by omega, by omega⟩ (by omega)

/-- All squares lie in the box. -/
theorem Moves.inside (M : Moves k a e d t φ) (e0 : 0 < e) (hk : k * e ≤ 1 / 20) (h3 : 3 ≤ k) (d0 : 0 ≤ d)
    (d1 : d ≤ e / 500) (ha : 1 ≤ a) (hak : a + 1 < k) {x : ℕ × ℕ} (hx : x ∈ filled k a) :
    openSquare (centreAt k a d t φ x) (angleAt k a t x) ⊆ rect 0 (k - d) 0 (k - d) := by
  have K : (3 : ℝ) ≤ k := by exact_mod_cast h3
  have e1 : e ≤ 1 / 60 := by nlinarith
  obtain ⟨c, r⟩ := x
  simp only [filled, mem_filter, mem_product, mem_range] at hx
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ck : (c : ℝ) + 1 ≤ k := by exact_mod_cast hx.1.1
  have rk : (r : ℝ) + 1 ≤ k := by exact_mod_cast hx.1.2
  have z : (Real.cos 0 + Real.sin 0) / 2 = 1 / 2 := by rw [Real.cos_zero, Real.sin_zero, add_zero]
  by_cases l1 : c + r < a
  · have h1 : (c : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : c + 2 ≤ k)
    have h2 : (r : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : r + 2 ≤ k)
    simp only [centreAt, angleAt, l1, ite_true]
    rw [← neg_zero]
    refine box_of_reach (by rw [Real.sin_zero]) (by rw [Real.cos_zero]; norm_num) ?_ ?_ <;> rw [z] <;>
      constructor <;> dsimp only <;> linarith
  by_cases m1 : a + k ≤ c + r
  · have h1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    have h2 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    simp only [centreAt, angleAt, l1, m1, ite_true, ite_false]
    rw [← neg_zero]
    refine box_of_reach (by rw [Real.sin_zero]) (by rw [Real.cos_zero]; norm_num) ?_ ?_ <;> rw [z] <;>
      constructor <;> dsimp only <;> linarith
  have S : Slanted k a c r := ⟨hx.1, by omega, by omega⟩
  simp only [centreAt, angleAt, l1, m1, ite_false]
  obtain ⟨⟨s1, s2⟩, c1, c2, c3⟩ := M.trig e0 e1 c
  have hC : 0 < Real.cos (t c) := by nlinarith
  have R := M.lift_range e0 hk h3 d0 d1 ha hak S
  have F := abs_le.1 (M.small c r S)
  refine box_of_reach (by linarith) hC.le ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> dsimp only
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · have := M.left r S
      push_cast; linarith
    · have : (1 : ℝ) ≤ c := by exact_mod_cast hc
      linarith [F.1]
  · rcases (Nat.succ_le_of_lt hx.1.1).eq_or_lt with hc | hc
    · have := M.right c r hc S
      linarith
    · have : (c : ℝ) + 2 ≤ k := by exact_mod_cast hc
      linarith [F.2]
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · have g : a < c := by omega
      have : moveUp k a d t φ c 0 = (Real.cos (t c) + Real.sin (t c) - 1) / 2 := by
        unfold moveUp foot
        rw [ite_eq_right (by omega), ite_eq_right (by omega), div_eq_iff hC.ne']
        push_cast; ring
      rw [this]; push_cast; linarith
    · have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      rcases lt_trichotomy c a with g | g | g
      · linarith [(R.1 g).1]
      · linarith [(abs_le.1 (R.2.1 g)).1]
      · linarith [(R.2.2 g).1]
  · rcases (Nat.succ_le_of_lt hx.1.2).eq_or_lt with hr | hr
    · have g : c < a := by omega
      have er : (r : ℝ) = k - 1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast hr
      have er' : r = k - 1 := by omega
      have : moveUp k a d t φ c r = -d - (Real.cos (t c) + Real.sin (t c) - 1) / 2 := by
        unfold moveUp foot
        rw [ite_eq_left g, div_eq_iff hC.ne', er, ← er']
        ring
      rw [this, er]; linarith
    · have : (r : ℝ) + 2 ≤ k := by exact_mod_cast hr
      rcases lt_trichotomy c a with g | g | g
      · linarith [(R.1 g).2]
      · linarith [(abs_le.1 (R.2.1 g)).2]
      · linarith [(R.2.2 g).2]

theorem card_filled (hak : a + 1 < k) : (filled k a).card = k ^ 2 - k - 1 := by
  have e : filled k a = (range k ×ˢ range k) \ ((range (a + 1)).image (fun c => (c, a - c)) ∪
      (Ico a k).image fun c => (c, a + k - 1 - c)) := by
    ext ⟨c, r⟩
    simp only [filled, mem_filter, mem_product, mem_range, mem_sdiff, mem_union, mem_image, mem_Ico, Prod.mk.injEq,
      not_or, not_exists, not_and]
    refine ⟨fun h => ⟨h.1, fun x hx h1 h2 => by omega, fun x hx h1 h2 => by omega⟩,
      fun h => ⟨h.1, fun g => h.2.1 c (by omega) rfl (by omega), fun g => h.2.2 c (by omega) rfl (by omega)⟩⟩
  have i : ∀ (A : Finset ℕ) (f : ℕ → ℕ), (A.image fun c => (c, f c)).card = A.card := fun A f =>
    card_image_of_injective _ fun x y h => (Prod.mk.inj h).1
  rw [e, card_sdiff_of_subset, card_union_of_disjoint, i, i, card_product, card_range, card_range, Nat.card_Ico, sq]
  · rw [show a + 1 + (k - a) = k + 1 by omega, Nat.sub_sub]
  · refine disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.1 h1
    obtain ⟨v, hv, h⟩ := mem_image.1 h2
    simp only [mem_range, mem_Ico, Prod.mk.injEq] at hu hv h
    omega
  · intro x hx
    simp only [mem_union, mem_image, mem_range, mem_Ico] at hx
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp only [mem_product, mem_range] <;> omega

/-- The packing that belongs to the moves. -/
theorem Moves.packing (M : Moves k a e d t φ) (e0 : 0 < e) (hk : k * e ≤ 1 / 20) (h3 : 3 ≤ k) (d0 : 0 ≤ d)
    (d1 : d ≤ e / 500) (ha : 1 ≤ a) (hak : a + 1 < k) :
    ∃ (c : Fin (k ^ 2 - k - 1) → Pt) (θ : Fin (k ^ 2 - k - 1) → ℝ), (∀ i, |θ i| ≤ e) ∧
      (∀ i, unitSquare (c i) (θ i) ⊆ board (k - d)) ∧
      ∀ i j, i ≠ j → Disjoint (openSquare (c i) (θ i)) (openSquare (c j) (θ j)) := by
  let f := (filled k a).equivFinOfCardEq (card_filled hak)
  refine ⟨fun i => centreAt k a d t φ (f.symm i).1, fun i => angleAt k a t (f.symm i).1, fun i => ?_, fun i => ?_,
    fun i j hij => ?_⟩
  · dsimp only [angleAt]
    split_ifs
    · rw [abs_zero]; exact e0.le
    · rw [abs_zero]; exact e0.le
    · have := M.tilt (f.symm i).1.1
      rw [abs_neg, abs_of_nonneg (by linarith)]; exact this.2
  · exact closed_of_open (M.inside e0 hk h3 d0 d1 ha hak (f.symm i).2)
  · have ne : (f.symm i).1 ≠ (f.symm j).1 := fun h => hij (f.symm.injective (Subtype.ext h))
    rcases lt_trichotomy (f.symm i).1.1 (f.symm j).1.1 with h | h | h
    · exact M.disjoint e0 hk h3 d0 d1 ha hak (f.symm i).2 (f.symm j).2 (.inl h)
    · rcases lt_trichotomy (f.symm i).1.2 (f.symm j).1.2 with h' | h' | h'
      · exact M.disjoint e0 hk h3 d0 d1 ha hak (f.symm i).2 (f.symm j).2 (.inr ⟨h, h'⟩)
      · exact absurd (Prod.ext h h') ne
      · exact (M.disjoint e0 hk h3 d0 d1 ha hak (f.symm j).2 (f.symm i).2 (.inr ⟨h.symm, h'⟩)).symm
    · exact (M.disjoint e0 hk h3 d0 d1 ha hak (f.symm j).2 (f.symm i).2 (.inl h)).symm

end Proof

/-! ## The moves -/

noncomputable section Formula

variable (k a f : ℕ) (e d : ℝ)

/-- The first and the last `f` stacks lean by `e`, those in the middle by `7 e / 8`. -/
def tiltOf (c : ℕ) : ℝ := if c < f ∨ k ≤ c + f then e else 7 / 8 * e

/-- The number of steps between two middle columns on the way to column `c`. -/
def midSteps (c : ℕ) : ℕ := min (c - f) (k - 2 * f - 1)

/-- What the changes of tilt and the terms of second order need on the way to column `c`. -/
def spare (c : ℕ) : ℝ := (if f ≤ c then e / 16 else 0) + (if k ≤ c + f then e / 16 else 0) + 2 * e ^ 2 * c

/-- The least move that the left wall asks for. -/
def fromWall (c r : ℕ) : ℝ := e / 2 - e * (a + 1 - r : ℕ) + (min (a + 1 - r) (midSteps k f c) : ℕ) * (e / 8)

/-- The least move that the squares at the top wall ask for. They are as far to the right as the right wall allows. -/
def fromTop (c r : ℕ) : ℝ :=
  (k - 1 - a + 1 / 2) * e - (k - 2 * f) * (e / 8) - 2 * (k - 1) * e ^ 2 - d - e * (k - 1 - r : ℕ) +
    midSteps k f c * (e / 8)

/-- The move across of the leaning square in cell `(c, r)`. -/
def moveOf (c r : ℕ) : ℝ := max (fromWall k a f e c r) (fromTop k a f e d c r) + spare k f e c

end Formula

section Formula

variable {k a f : ℕ} {e d : ℝ}

theorem spare_step (e0 : 0 < e) (hf : 2 * f < k) (c : ℕ) :
    spare k f e c + |tiltOf k f e c - tiltOf k f e (c + 1)| / 2 + 2 * e ^ 2 = spare k f e (c + 1) := by
  have h1 : |e - 7 / 8 * e| = e / 8 := by rw [abs_of_nonneg (by linarith)]; ring
  have h2 : |7 / 8 * e - e| = e / 8 := by rw [abs_sub_comm, h1]
  unfold spare tiltOf
  push_cast
  split_ifs <;> first | omega | (simp only [sub_self, abs_zero, h1, h2]; ring)

theorem midSteps_step (hf : 2 * f < k) (e0 : 0 < e) (c : ℕ) :
    midSteps k f (c + 1) = midSteps k f c + 1 ∧ max (tiltOf k f e c) (tiltOf k f e (c + 1)) = 7 / 8 * e ∨
      midSteps k f (c + 1) = midSteps k f c ∧ max (tiltOf k f e c) (tiltOf k f e (c + 1)) = e := by
  have h1 : max e (7 / 8 * e) = e := max_eq_left (by linarith)
  have h2 : max (7 / 8 * e) e = e := max_eq_right (by linarith)
  unfold midSteps tiltOf
  by_cases h : f ≤ c ∧ c + 1 + f < k
  · left
    rw [ite_eq_right (by omega), ite_eq_right (by omega), max_self]
    exact ⟨by omega, rfl⟩
  · right
    refine ⟨by omega, ?_⟩
    split_ifs <;> first | omega | exact max_self _

/-- A stack whose end square has moved by `Φ` against its lean saves about `A e u`. -/
theorem saves {A Φ s u : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 60) (hA : 0 ≤ A) (hA1 : A * e ≤ 1 / 20) (hΦ : A * e ≤ Φ)
    (s0 : 0 ≤ s) (hs : u - e ^ 3 / 6 ≤ s) : A * e * u - e ^ 2 / 1000 ≤ Φ * s := by
  have h1 := mul_le_mul_of_nonneg_right hΦ s0
  have h2 := mul_le_mul_of_nonneg_left hs (mul_nonneg hA e0.le)
  have h3 : A * e * (e ^ 3 / 6) ≤ 1 / 20 * (e ^ 3 / 6) := mul_le_mul_of_nonneg_right hA1 (by positivity)
  have h4 : e ^ 3 ≤ e ^ 2 / 60 := by nlinarith [sq_nonneg e]
  linarith [sq_nonneg e]

set_option maxHeartbeats 1000000 in
/-- The formula has all the properties that the packing needs. -/
theorem moves_of_formula (hk : 10 ≤ k) (ha : 2 * a + 1 = k ∨ 2 * a + 2 = k) (hf : 20 * f ≤ 7 * k ∧ 7 * k < 20 * f + 20)
    (e0 : 0 < e) (ke : k * e ≤ 1 / 20) (hd : d = k * e ^ 2 / 27) :
    Moves k a e d (tiltOf k f e) (moveOf k a f e d) := by
  have K : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : e ≤ 1 / 200 := by nlinarith
  have f1 : 3 ≤ f := by omega
  have f2 : 2 * f < k := by omega
  have fa : f ≤ a := by omega
  have ha1 : 2 * (a : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : 2 * a + 1 ≤ k)
  have ha2 : (k : ℝ) ≤ 2 * a + 2 := by exact_mod_cast (by omega : k ≤ 2 * a + 2)
  have hf1 : 20 * (f : ℝ) ≤ 7 * k := by exact_mod_cast hf.1
  have hf2 : 7 * (k : ℝ) + 1 ≤ 20 * f + 20 := by exact_mod_cast hf.2
  have E0 := sq_nonneg e
  have kee : k * e ^ 2 ≤ e / 20 := by nlinarith
  have kee0 : 0 ≤ k * e ^ 2 := by positivity
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have d1 : d ≤ e / 540 := by rw [hd]; linarith
  have sp : ∀ c, c < k → 2 * e ^ 2 * c ≤ 2 * e ^ 2 * (k - 1) ∧ 0 ≤ 2 * e ^ 2 * (c : ℝ) := fun c hc => by
    have : (c : ℝ) ≤ k - 1 := by rw [le_sub_iff_add_le]; exact_mod_cast hc
    exact ⟨mul_le_mul_of_nonneg_left this (by positivity), by positivity⟩
  have tr : ∀ c, 7 / 8 * e ≤ tiltOf k f e c ∧ tiltOf k f e c ≤ e := fun c => by
    unfold tiltOf; split_ifs <;> constructor <;> linarith
  have trig : ∀ c, tiltOf k f e c - e ^ 3 / 6 ≤ Real.sin (tiltOf k f e c) ∧ 0 ≤ Real.sin (tiltOf k f e c) ∧
      Real.sin (tiltOf k f e c) ≤ e ∧ 1 - Real.cos (tiltOf k f e c) ≤ tiltOf k f e c ^ 2 / 2 ∧
      Real.cos (tiltOf k f e c) ≤ 1 := fun c => by
    obtain ⟨h1, h2⟩ := tr c
    have t0 : 0 < tiltOf k f e c := by linarith
    have h3 := Real.sin_gt_sub_cube t0
    have h4 : tiltOf k f e c ^ 3 ≤ e ^ 3 := pow_le_pow_left₀ t0.le h2 3
    have h5 := Real.one_sub_sq_div_two_le_cos (x := tiltOf k f e c)
    have h6 : e ^ 3 ≤ e := by nlinarith
    exact ⟨by linarith, by linarith, (Real.sin_le t0.le).trans h2, by linarith, Real.cos_le_one _⟩
  have join : ∀ {c r c' r' : ℕ} {x : ℝ}, fromWall k a f e c r + x ≤ fromWall k a f e c' r' →
      fromTop k a f e d c r + x ≤ fromTop k a f e d c' r' →
      max (fromWall k a f e c r) (fromTop k a f e d c r) + x ≤ max (fromWall k a f e c' r') (fromTop k a f e d c' r') :=
    fun h1 h2 => by rw [← max_add_add_right]; exact max_le_max h1 h2
  have ms : ∀ c, midSteps k f c ≤ midSteps k f (c + 1) := fun c => by
    rcases midSteps_step f2 e0 c with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  refine ⟨tr, fun c => ?_, fun c r S => ?_, fun c r _ _ => ?_, fun c r S S' => ?_, fun r S => ?_, fun c r hc S => ?_,
    fun c hc => ?_, fun c hc hck => ?_⟩
  · obtain ⟨h1, h2⟩ := tr c
    obtain ⟨h3, h4⟩ := tr (c + 1)
    rw [abs_le]; constructor <;> linarith
  · -- all moves are small
    obtain ⟨p1, p2⟩ := sp c S.1.1
    have q : 0 ≤ spare k f e c ∧ spare k f e c ≤ e / 8 + e / 10 := by
      unfold spare; constructor <;> split_ifs <;> linarith
    have m1 : (midSteps k f c : ℝ) + 2 * f + 1 ≤ k := by
      exact_mod_cast (by unfold midSteps; omega : midSteps k f c + 2 * f + 1 ≤ k)
    have w1 : ((min (a + 1 - r) (midSteps k f c) : ℕ) : ℝ) ≤ (a + 1 - r : ℕ) := by exact_mod_cast min_le_left _ _
    have w2 : ((a + 1 - r : ℕ) : ℝ) ≤ a + 1 := by exact_mod_cast Nat.sub_le _ _
    have w0 : (0 : ℝ) ≤ (min (a + 1 - r) (midSteps k f c) : ℕ) := Nat.cast_nonneg _
    have w3 : (0 : ℝ) ≤ (a + 1 - r : ℕ) := Nat.cast_nonneg _
    have n0 : (0 : ℝ) ≤ (k - 1 - r : ℕ) := Nat.cast_nonneg _
    have z1 := mul_le_mul_of_nonneg_right w1 e0.le
    have z2 := mul_le_mul_of_nonneg_right w2 e0.le
    have z3 := mul_nonneg w0 e0.le
    have z4 := mul_nonneg w3 e0.le
    have z5 := mul_nonneg n0 e0.le
    have z6 := mul_le_mul_of_nonneg_right m1 e0.le
    have z7 := mul_le_mul_of_nonneg_right ha1 e0.le
    have z8 := mul_le_mul_of_nonneg_right ha2 e0.le
    have up1 : fromWall k a f e c r ≤ e / 2 := by unfold fromWall; linarith
    have up2 : fromTop k a f e d c r ≤ (k / 2 + 1 / 2) * e := by
      unfold fromTop; linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k - 1) E0]
    have lo1 : -(a + 1) * e ≤ fromWall k a f e c r := by unfold fromWall; linarith
    have lo2 := le_max_left (fromWall k a f e c r) (fromTop k a f e d c r)
    have up3 : max (fromWall k a f e c r) (fromTop k a f e d c r) ≤ (k / 2 + 1 / 2) * e := max_le (by nlinarith) up2
    unfold moveOf
    rw [abs_le]
    constructor <;> linarith [q.1, q.2]
  · -- the same row
    have h := spare_step e0 f2 c
    have m : (midSteps k f c : ℝ) ≤ midSteps k f (c + 1) := by exact_mod_cast ms c
    have m' : ((min (a + 1 - r) (midSteps k f c) : ℕ) : ℝ) ≤ (min (a + 1 - r) (midSteps k f (c + 1)) : ℕ) := by
      exact_mod_cast min_le_min_left _ (ms c)
    have z1 := mul_le_mul_of_nonneg_right m e0.le
    have z2 := mul_le_mul_of_nonneg_right m' e0.le
    have := join (c := c) (r := r) (c' := c + 1) (r' := r) (x := 0) (by unfold fromWall; linarith)
      (by unfold fromTop; linarith)
    unfold moveOf
    linarith
  · -- one row down
    have h := spare_step e0 f2 c
    have hr := S.1.2
    have n1 : ((k - 1 - r : ℕ) : ℝ) = (k - 1 - (r + 1) : ℕ) + 1 := by
      exact_mod_cast (by omega : k - 1 - r = k - 1 - (r + 1) + 1)
    have := join (c := c) (r := r + 1) (c' := c + 1) (r' := r) (x := -max (tiltOf k f e c) (tiltOf k f e (c + 1))) ?_ ?_
    · unfold moveOf
      linarith
    · rcases midSteps_step f2 e0 c with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rw [g2] <;> unfold fromWall <;>
        rw [g1] <;> rcases Nat.lt_or_ge r (a + 1) with g | g
      · rw [show a + 1 - r = a + 1 - (r + 1) + 1 by omega, Nat.succ_min_succ]
        push_cast; linarith
      · rw [show a + 1 - r = 0 by omega, show a + 1 - (r + 1) = 0 by omega, Nat.zero_min, Nat.zero_min]
        linarith
      · have m : ((min (a + 1 - (r + 1)) (midSteps k f c) : ℕ) : ℝ) ≤ (min (a + 1 - r) (midSteps k f c) : ℕ) := by
          exact_mod_cast min_le_min_right _ (by omega)
        have z1 := mul_le_mul_of_nonneg_right m e0.le
        have : ((a + 1 - r : ℕ) : ℝ) = (a + 1 - (r + 1) : ℕ) + 1 := by
          exact_mod_cast (by omega : a + 1 - r = a + 1 - (r + 1) + 1)
        rw [this]; linarith
      · rw [show a + 1 - r = 0 by omega, show a + 1 - (r + 1) = 0 by omega]
        linarith
    · rcases midSteps_step f2 e0 c with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rw [g2] <;> unfold fromTop <;>
        rw [g1, n1] <;> push_cast <;> linarith
  · -- the left wall
    have hr := S.2.1
    have h1 : fromWall k a f e 0 r = e / 2 := by
      unfold fromWall
      rw [show a + 1 - r = 0 by omega, Nat.zero_min]; push_cast; ring
    have h2 : 0 ≤ spare k f e 0 := by unfold spare; push_cast; split_ifs <;> linarith
    have h3 := le_max_left (fromWall k a f e 0 r) (fromTop k a f e d 0 r)
    unfold moveOf
    linarith
  · -- the right wall
    have hr := S.2.2
    have cr : (c : ℝ) = k - 1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast hc
    have h1 : spare k f e c = e / 8 + 2 * e ^ 2 * (k - 1) := by
      unfold spare; rw [ite_eq_left (by omega), ite_eq_left (by omega), cr]; ring
    have m1 : (midSteps k f c : ℝ) = k - 2 * f - 1 := by
      have : (midSteps k f c : ℝ) + 2 * f + 1 = k := by
        exact_mod_cast (by unfold midSteps; omega : midSteps k f c + 2 * f + 1 = k)
      linarith
    have w1 : ((min (a + 1 - r) (midSteps k f c) : ℕ) : ℝ) ≤ (a + 1 - r : ℕ) := by exact_mod_cast min_le_left _ _
    have w2 : (2 : ℝ) ≤ (a + 1 - r : ℕ) := by exact_mod_cast (by omega : 2 ≤ a + 1 - r)
    have n1 : (k : ℝ) - a ≤ (k - 1 - r : ℕ) := by
      rw [sub_le_iff_le_add]; exact_mod_cast (by omega : k ≤ k - 1 - r + a)
    have z1 := mul_le_mul_of_nonneg_right w1 e0.le
    have z2 := mul_le_mul_of_nonneg_right w2 e0.le
    have z3 := mul_le_mul_of_nonneg_right n1 e0.le
    have : max (fromWall k a f e c r) (fromTop k a f e d c r) ≤ -d - e / 2 - (e / 8 + 2 * e ^ 2 * (k - 1)) :=
      max_le (by unfold fromWall; linarith) (by unfold fromTop; rw [m1]; linarith)
    unfold moveOf
    linarith
  · -- hanging stacks
    obtain ⟨s1, s0, s2, u1, u2⟩ := trig c
    obtain ⟨p1, p2⟩ := sp c (by omega)
    have L0 : (0 : ℝ) ≤ k - 2 - a + c := by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    have LU := mul_le_mul_of_nonneg_left u1 L0
    have big : fromTop k a f e d c (k - 1) + spare k f e c ≤ moveOf k a f e d c (k - 1) := by
      unfold moveOf; linarith [le_max_right (fromWall k a f e c (k - 1)) (fromTop k a f e d c (k - 1))]
    rcases Nat.lt_or_ge c f with g | g
    · have t1 : tiltOf k f e c = e := ite_eq_left (.inl g)
      have m1 : midSteps k f c = 0 := by unfold midSteps; omega
      have cf : (c : ℝ) + 1 ≤ f := by exact_mod_cast g
      have v : (k - 1 - a + 1 / 2 - (k - 2 * f) / 8 - 102 / 1000) * e ≤ moveOf k a f e d c (k - 1) := by
        refine le_trans ?_ big
        unfold fromTop spare
        rw [m1, Nat.sub_self, ite_eq_right (by omega), ite_eq_right (by omega)]
        push_cast; linarith
      have V := saves e0 (by linarith) (by linarith) (by nlinarith) v s0 s1
      have H : (k : ℝ) / 27 + (k - 2 - a + c) / 2 + 1 / 1000 ≤
          k - 1 - a + 1 / 2 - (k - 2 * f) / 8 - 102 / 1000 := by linarith
      have := mul_le_mul_of_nonneg_right H E0
      rw [t1] at LU V ⊢
      linarith
    · have t1 : tiltOf k f e c = 7 / 8 * e := ite_eq_right (by omega)
      have m1 : (midSteps k f c : ℝ) = c - f := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast (by unfold midSteps; omega : midSteps k f c + f = c)
      have cf : (f : ℝ) ≤ c := by exact_mod_cast g
      have ca : (c : ℝ) + 1 ≤ a := by exact_mod_cast hc
      have v : (k - 1 - a + 1 / 2 - (k - f - c) / 8 + 1 / 16 - 102 / 1000) * e ≤ moveOf k a f e d c (k - 1) := by
        refine le_trans ?_ big
        unfold fromTop spare
        rw [m1, Nat.sub_self, ite_eq_left g, ite_eq_right (by omega)]
        push_cast; linarith
      have V := saves e0 (by linarith) (by linarith) (by nlinarith) v s0 s1
      have H : (k : ℝ) / 27 + (k - 2 - a + c) * (49 / 128) + 1 / 1000 ≤
          (k - 1 - a + 1 / 2 - (k - f - c) / 8 + 1 / 16 - 102 / 1000) * (7 / 8) := by linarith
      have := mul_le_mul_of_nonneg_right H E0
      rw [t1] at LU V ⊢
      linarith
  · -- standing stacks
    obtain ⟨s1, s0, s2, u1, u2⟩ := trig c
    obtain ⟨p1, p2⟩ := sp c hck
    have ca : (a : ℝ) + 1 ≤ c := by exact_mod_cast hc
    have ck : (c : ℝ) + 1 ≤ k := by exact_mod_cast hck
    have L0 : (0 : ℝ) ≤ a + k - 2 - c := by linarith
    have LU := mul_le_mul_of_nonneg_left u1 L0
    have de : d * (Real.sin (tiltOf k f e c) + Real.cos (tiltOf k f e c)) ≤ d * (e + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) d0
    have de' : d * e ≤ e ^ 2 / 540 := by nlinarith
    have w1 : ((min (a + 1 - 0) (midSteps k f c) : ℕ) : ℝ) ≤ midSteps k f c := by exact_mod_cast min_le_right _ _
    have z1 := mul_le_mul_of_nonneg_right w1 e0.le
    have n1 : ((k - 1 - 0 : ℕ) : ℝ) = k - 1 := by rw [eq_sub_iff_add_eq]; exact_mod_cast (by omega : k - 1 - 0 + 1 = k)
    have ends : ∀ {A u : ℝ}, 0 ≤ A → A ≤ k → tiltOf k f e c = u → moveOf k a f e d c 0 ≤ -(A * e) →
        (k / 27 + 1 / 540 + 1 / 1000) * e ^ 2 + (a + k - 2 - c) * (u ^ 2 / 2) ≤ A * e * u →
        (a + k - 2 - c) * (1 - Real.cos (tiltOf k f e c)) + d * (Real.sin (tiltOf k f e c) +
          Real.cos (tiltOf k f e c)) ≤ -(moveOf k a f e d c 0) * Real.sin (tiltOf k f e c) := fun {A u} A0 A1 t1 v H => by
      have V := saves e0 (by linarith) A0 ((mul_le_mul_of_nonneg_right A1 e0.le).trans ke)
        (by linarith : A * e ≤ -moveOf k a f e d c 0) s0 s1
      rw [t1] at LU V de ⊢
      linarith
    rcases Nat.lt_or_ge (c + f) k with g | g
    · have t1 : tiltOf k f e c = 7 / 8 * e := ite_eq_right (by omega)
      have m1 : (midSteps k f c : ℝ) = c - f := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast (by unfold midSteps; omega : midSteps k f c + f = c)
      have h1 : spare k f e c = e / 16 + 2 * e ^ 2 * c := by
        unfold spare; rw [ite_eq_left (by omega), ite_eq_right (by omega)]; ring
      have cf : (c : ℝ) + f + 1 ≤ k := by exact_mod_cast g
      rw [m1] at z1
      rcases max_choice (fromWall k a f e c 0) (fromTop k a f e d c 0) with x | x
      · refine ends (A := a + 1 / 2 - (c - f) / 8 - 1 / 16 - 1 / 10) (by linarith) (by linarith) t1 ?_ ?_
        · unfold moveOf; rw [x, h1]; unfold fromWall
          push_cast at z1 ⊢; linarith
        · have H : (k : ℝ) / 27 + 1 / 540 + 1 / 1000 + (a + k - 2 - c) * (49 / 128) ≤
              (a + 1 / 2 - (c - f) / 8 - 1 / 16 - 1 / 10) * (7 / 8) := by linarith
          have := mul_le_mul_of_nonneg_right H E0
          linarith
      · refine ends (A := a - 1 / 2 + (k - f - c) / 8 - 1 / 16) (by linarith) (by linarith) t1 ?_ ?_
        · unfold moveOf; rw [x, h1]; unfold fromTop
          rw [m1, n1]; linarith
        · have H : (k : ℝ) / 27 + 1 / 540 + 1 / 1000 + (a + k - 2 - c) * (49 / 128) ≤
              (a - 1 / 2 + (k - f - c) / 8 - 1 / 16) * (7 / 8) := by linarith
          have := mul_le_mul_of_nonneg_right H E0
          linarith
    · have t1 : tiltOf k f e c = e := ite_eq_left (.inr g)
      have m1 : (midSteps k f c : ℝ) = k - 2 * f - 1 := by
        have : (midSteps k f c : ℝ) + 2 * f + 1 = k := by
          exact_mod_cast (by unfold midSteps; omega : midSteps k f c + 2 * f + 1 = k)
        linarith
      have h1 : spare k f e c = e / 8 + 2 * e ^ 2 * c := by
        unfold spare; rw [ite_eq_left (by omega), ite_eq_left g]; ring
      have cf : (k : ℝ) ≤ c + f := by exact_mod_cast g
      rw [m1] at z1
      rcases max_choice (fromWall k a f e c 0) (fromTop k a f e d c 0) with x | x
      · refine ends (A := a + 1 / 2 - (k - 2 * f) / 8 - 1 / 10) (by linarith) (by linarith) t1 ?_ ?_
        · unfold moveOf; rw [x, h1]; unfold fromWall
          push_cast at z1 ⊢; linarith
        · have H : (k : ℝ) / 27 + 1 / 540 + 1 / 1000 + (a + k - 2 - c) / 2 ≤
              a + 1 / 2 - (k - 2 * f) / 8 - 1 / 10 := by linarith
          have := mul_le_mul_of_nonneg_right H E0
          linarith
      · refine ends (A := a - 1 / 2) (by linarith) (by linarith) t1 ?_ ?_
        · unfold moveOf; rw [x, h1]; unfold fromTop
          rw [m1, n1]; linarith
        · have H : (k : ℝ) / 27 + 1 / 540 + 1 / 1000 + (a + k - 2 - c) / 2 ≤ a - 1 / 2 := by linarith
          have := mul_le_mul_of_nonneg_right H E0
          linarith

/-- **The gain from small tilts grows in proportion to `k`.** For `k ≥ 3` and `0 < e ≤ 1 / (20 k)`, `k² - k - 1` unit
squares, each tilted by at most `e`, fit in side `k - k e² / 27`. -/
theorem linear_gain (hk : 3 ≤ k) (e0 : 0 < e) (he : e ≤ 1 / (20 * k)) :
    ∃ (c : Fin (k ^ 2 - k - 1) → Pt) (θ : Fin (k ^ 2 - k - 1) → ℝ), (∀ i, |θ i| ≤ e) ∧
      (∀ i, unitSquare (c i) (θ i) ⊆ board (k - k * e ^ 2 / 27)) ∧
      ∀ i j, i ≠ j → Disjoint (openSquare (c i) (θ i)) (openSquare (c j) (θ j)) := by
  have K : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have ke : k * e ≤ 1 / 20 := by
    rw [le_div_iff₀ (by linarith)] at he; linarith
  rcases Nat.lt_or_ge k 10 with h | h
  · have K' : (k : ℝ) ≤ 9 := by exact_mod_cast (by omega : k ≤ 9)
    obtain ⟨c, θ, h1, h2, h3⟩ := small_tilts hk e0
      (he.trans (one_div_le_one_div_of_le (by linarith) (by linarith)))
    refine ⟨c, θ, fun i => ?_, fun i z hz => ?_, h3⟩
    · rcases h1 i with g | g <;> rw [g]
      · rw [abs_zero]; exact e0.le
      · rw [abs_neg, abs_of_pos e0]
    · have side : k - e ^ 2 + k * e ^ 3 ≤ k - k * e ^ 2 / 27 := by nlinarith [sq_nonneg e]
      obtain ⟨z1, z2, z3, z4⟩ := h2 i hz
      exact ⟨z1, z2.trans side, z3, z4.trans side⟩
  · have M := moves_of_formula (k := k) (a := (k - 1) / 2) (f := 7 * k / 20) h (by omega) (by omega) e0 ke rfl
    exact M.packing e0 ke hk (by positivity) (by nlinarith [sq_nonneg e]) (by omega) (by omega)

end Formula

end Theory
