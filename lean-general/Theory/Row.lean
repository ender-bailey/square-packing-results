import Theory.RowPoly
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# How far a tilted square is pushed from a wall

Tilts are given by `t`, the tangent of half the angle, so `|t| ≤ √2 - 1` covers all of them up to
quarter turns. With `W = √2 - 1` the four functions below are the slope `q`, its excess `F = √(1+q²) - 1`,
the excess half width `w`, and `N`, the distance that a side of the first square enforces.
-/

namespace Theory

noncomputable section

/-- Slope of a square whose half angle has tangent `t`. -/
def qt (t : ℝ) : ℝ := 2 * t / (1 - t ^ 2)
/-- `1 / cos - 1`. -/
def Ft (t : ℝ) : ℝ := 2 * t ^ 2 / (1 - t ^ 2)
/-- `(cos + |sin| - 1) / 2`: how much further than `1/2` a square reaches. -/
def wt (t : ℝ) : ℝ := |t| * (1 - |t|) / (1 + t ^ 2)
/-- Distance along the first square's side direction, divided by its cosine. -/
def Nt (p o : ℝ) : ℝ := (1 + p * o) * (1 + p * o + |p - o|) / ((1 - p ^ 2) * (1 + o ^ 2))

/-- Two neighbours in a row, the second one `dx` to the right and `dy` higher, are separated by the
side direction of `p` that is nearly horizontal, or by the one that is nearly vertical. -/
def Apart (p o dx dy : ℝ) : Prop := Nt p o - qt p * dy ≤ dx ∨ Nt p o - |dy| ≤ |qt p| * dx

variable {a b W : ℝ}

theorem den_pos (hW : W ^ 2 + 2 * W = 1) (h : |a| ≤ W) : 0 < 1 - a ^ 2 := by
  have h0 := (abs_nonneg a).trans h
  have : a ^ 2 ≤ W ^ 2 := sq_le_sq' (by linarith [neg_abs_le a]) ((le_abs_self a).trans h)
  nlinarith

theorem qt_neg (t : ℝ) : qt (-t) = -qt t := by unfold qt; rw [neg_sq]; ring
theorem Ft_neg (t : ℝ) : Ft (-t) = Ft t := by unfold Ft; rw [neg_sq]
theorem wt_neg (t : ℝ) : wt (-t) = wt t := by unfold wt; rw [neg_sq, abs_neg]
theorem Nt_neg (p o : ℝ) : Nt (-p) (-o) = Nt p o := by
  unfold Nt
  rw [neg_sq, neg_sq, neg_mul_neg, show -p - -o = -(p - o) by ring, abs_neg]

theorem Ft_eq (t : ℝ) : Ft t = t * qt t := by unfold Ft qt; ring

theorem qt_nonneg (hW : W ^ 2 + 2 * W = 1) (h0 : 0 ≤ a) (h : a ≤ W) : 0 ≤ qt a := by
  have := den_pos hW (show |a| ≤ W by rwa [abs_of_nonneg h0])
  unfold qt; positivity

theorem qt_mono (hW : W ^ 2 + 2 * W = 1) (h0 : 0 ≤ a) (h : a ≤ b) (hb : b ≤ W) : qt a ≤ qt b := by
  have h1 := den_pos hW (show |a| ≤ W by rw [abs_of_nonneg h0]; linarith)
  have h2 := den_pos hW (show |b| ≤ W by rwa [abs_of_nonneg (h0.trans h)])
  unfold qt
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg h0 (h0.trans h), mul_nonneg (mul_nonneg h0 (h0.trans h)) (sub_nonneg.2 h)]

theorem qt_eq_zero (hW : W ^ 2 + 2 * W = 1) (h : |a| ≤ W) (e : qt a = 0) : a = 0 := by
  have := den_pos hW h
  unfold qt at e
  rcases div_eq_zero_iff.1 e with e | e <;> linarith

/-! ### The eleven inequalities in two tilts -/

section
variable (hW : W ^ 2 + 2 * W = 1) (h0 : 0 ≤ a) (ha : a ≤ W) (h1 : 0 ≤ b) (hb : b ≤ W)
include hW h0 ha h1 hb

theorem dens : 0 < 1 - a ^ 2 ∧ 0 < 1 - b ^ 2 ∧ 0 < 1 + a ^ 2 ∧ 0 < 1 + b ^ 2 :=
  ⟨den_pos hW (by rwa [abs_of_nonneg h0]), den_pos hW (by rwa [abs_of_nonneg h1]), by positivity,
    by positivity⟩

theorem r1 (h : a ≤ b) : 0 ≤ wt a - wt b - 1 + Nt a b - qt a * b := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have P := poly_h1 h0 h hb hW
  have e : wt a - wt b - 1 + Nt a b - qt a * b =
      (-2*a*(a - b)) * (-a^2*b^2 - a^2 - a*b + a - b^2 + b) / ((1 - a ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt qt
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos (by linarith : a - b ≤ 0)]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]) P

theorem r2 (h : b ≤ a) : 0 ≤ wt a - wt b - 1 + Nt a b - Ft b - (qt a - qt b) * W := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have P := poly_h2 h1 h ha hW
  have e : wt a - wt b - 1 + Nt a b - Ft b - (qt a - qt b) * W =
      (2*(a - b)) * (-W*a^3*b^3 - W*a^3*b - W*a^2*b^2 - W*a^2 - W*a*b^3 - W*a*b - W*b^2 - W - a^3*b^3 + a^3*b^2 + a^3*b + a^3 + 2*a^2*b + 2*a*b^2 + b^3 - b^2 + b + 1) / ((1 - a ^ 2) * (1 - b ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt qt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by linarith) P

theorem r3 (h : a ≤ b) : 0 ≤ wt a - wt b - 1 + Nt b a - Ft b := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have e : wt a - wt b - 1 + Nt b a - Ft b =
      -2*(a - b)*(a*b + a - b^3 + b^2) / ((1 - b ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg (by linarith : 0 ≤ b - a)]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  have k1 : 0 ≤ b ^ 2 * (1 - b) := mul_nonneg (sq_nonneg _) (by nlinarith)
  have k2 := mul_nonneg h0 h1
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ a * b + a + b ^ 2 * (1 - b))]

theorem r3' (h : b ≤ a) : 0 ≤ wt a - wt b - 1 + Nt b a - Ft b := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have e : wt a - wt b - 1 + Nt b a - Ft b =
      2*(a - b)*(a*b^3 - a + b^3 + 1) / ((1 - b ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos (by linarith : b - a ≤ 0)]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  have k1 : 0 ≤ a * b ^ 3 := by positivity
  have k2 : 0 ≤ b ^ 3 := by positivity
  have k3 : a ≤ 1 := by nlinarith
  exact mul_nonneg (by linarith) (by linarith)

theorem r4 (h : b ≤ a) : 0 ≤ wt a - wt b - 1 + Nt b a - Ft b + Ft a - (qt a - qt b) * W := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have P := poly_h4 h1 h ha hW
  have e : wt a - wt b - 1 + Nt b a - Ft b + Ft a - (qt a - qt b) * W =
      (2) * (-W*a^4*b^3 - W*a^4*b + W*a^3*b^4 - W*a^3 + W*a*b^4 - W*a + W*b^3 + W*b - a^4*b^4 - a^4*b^3 + 2*a^4 + a^3*b^4 - a^3*b^3 - a^3*b - a^3 + a^2*b^3 + a^2*b - a*b^4 + a*b^3 + a*b + a - b^4 - b) / ((1 - a ^ 2) * (1 - b ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt qt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos (by linarith : b - a ≤ 0)]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by norm_num) P

theorem r5 : 0 ≤ wt a - wt b - 1 + Nt (-a) b - qt a * W := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have P := poly_h5 h0 ha h1 hb hW
  have e : wt a - wt b - 1 + Nt (-a) b - qt a * W =
      (2*a) * (-W*a^2*b^2 - W*a^2 - W*b^2 - W + a^3*b^2 + a^3 - a^2*b^2 - a^2*b - b + 1) / ((1 - a ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt qt
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos (by linarith : -a - b ≤ 0)]
    simp only [neg_sq]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by linarith) P

theorem r6 : 0 ≤ wt a - wt b - 1 + Nt b (-a) - Ft b := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have e : wt a - wt b - 1 + Nt b (-a) - Ft b =
      -2*(a + b^3)*(a*b + a + b - 1) / ((1 - b ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg (by linarith : 0 ≤ b - -a)]
    simp only [neg_sq]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  have k1 : 0 ≤ a + b ^ 3 := by positivity
  have k2 : a * b ≤ W * W := mul_le_mul ha hb h1 (h0.trans ha)
  nlinarith [mul_nonneg k1 (by nlinarith : 0 ≤ 1 - (a * b + a + b))]

theorem r7 : 0 ≤ wt a - wt b - 1 + Nt b (-a) - Ft b + Ft a - qt a * W := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have P := poly_h7 h0 ha h1 hb hW
  have e : wt a - wt b - 1 + Nt b (-a) - Ft b + Ft a - qt a * W =
      (2) * (W*a^3*b^4 - W*a^3 + W*a*b^4 - W*a - a^4*b^4 + a^4*b + 2*a^4 + a^3*b^4 + a^3*b^3 + a^3*b - a^3 - a^2*b^3 - a^2*b - a*b^4 - a*b^3 - a*b + a - b^4 + b^3) / ((1 - a ^ 2) * (1 - b ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt qt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg (by linarith : 0 ≤ b - -a)]
    simp only [neg_sq]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by norm_num) P

theorem v1 (h : a ≤ b) : 0 ≤ (Ft a - qt a * W + wt a - wt b - 1) * qt a + Nt a b - W := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have P := poly_va1 h0 h hb hW
  have e : (Ft a - qt a * W + wt a - wt b - 1) * qt a + Nt a b - W =
      (1) * (-W*a^6*b^2 - W*a^6 - 3*W*a^4*b^2 - 3*W*a^4 - 3*W*a^2*b^2 - 3*W*a^2 - W*b^2 - W - a^6*b^2 + a^6*b + 5*a^5*b^2 + 9*a^5 - 2*a^4*b^2 - a^4*b - 3*a^4 + 2*a^3*b^2 + 2*a^3 + 3*a^2*b^2 - a^2*b + 2*a^2 + a*b^2 - 3*a + b + 1) / ((1 - a ^ 2) * (1 - a ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt qt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos (by linarith : a - b ≤ 0)]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by norm_num) P

theorem v2 (h : b ≤ a) : 0 ≤ (Ft a - qt a * W + wt a - wt b - 1) * qt a + Nt a b - W := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have P := poly_va2 h1 h ha hW
  have e : (Ft a - qt a * W + wt a - wt b - 1) * qt a + Nt a b - W =
      (1) * (-W*a^6*b^2 - W*a^6 - 3*W*a^4*b^2 - 3*W*a^4 - 3*W*a^2*b^2 - 3*W*a^2 - W*b^2 - W - a^6*b^2 - a^6*b + 7*a^5*b^2 + 7*a^5 - 2*a^4*b^2 + a^4*b - 3*a^4 + 2*a^3*b^2 + 2*a^3 + 3*a^2*b^2 + a^2*b + 2*a^2 - a*b^2 - a - b + 1) / ((1 - a ^ 2) * (1 - a ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt qt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by norm_num) P

theorem v3 (h : a ≤ b) : 0 ≤ (Ft a - qt a * W + wt a - wt b - 1) * qt b + Nt b a - W := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have P := poly_vb1 h0 h hb hW
  have e : (Ft a - qt a * W + wt a - wt b - 1) * qt b + Nt b a - W =
      (1) * (-W*a^4*b^4 + W*a^4 - 4*W*a^3*b^3 - 4*W*a^3*b - 4*W*a*b^3 - 4*W*a*b + W*b^4 - W - a^4*b^4 + 7*a^4*b^3 + a^4*b^2 + 9*a^4*b - a^3*b^4 - 4*a^3*b^3 - 4*a^3*b + a^3 + a^2*b^4 - a^2 + a*b^4 + 4*a*b^3 + 4*a*b - a + b^3 - b^2 - b + 1) / ((1 - a ^ 2) * (1 - b ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt qt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg (by linarith : 0 ≤ b - a)]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by norm_num) P

theorem v4 (h : b ≤ a) : 0 ≤ (Ft a - qt a * W + wt a - wt b - 1) * qt b + Nt b a - W := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have P := poly_vb2 h1 h ha hW
  have e : (Ft a - qt a * W + wt a - wt b - 1) * qt b + Nt b a - W =
      (1) * (-W*a^4*b^4 + W*a^4 - 4*W*a^3*b^3 - 4*W*a^3*b - 4*W*a*b^3 - 4*W*a*b + W*b^4 - W - a^4*b^4 + 5*a^4*b^3 + a^4*b^2 + 7*a^4*b + a^3*b^4 - 4*a^3*b^3 - 4*a^3*b - a^3 + a^2*b^4 + 4*a^2*b^3 + 4*a^2*b - a^2 - a*b^4 + 4*a*b^3 + 4*a*b + a - b^3 - b^2 - 3*b + 1) / ((1 - a ^ 2) * (1 - b ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt qt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos (by linarith : b - a ≤ 0)]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by norm_num) P

theorem v5 : 0 ≤ (Ft a - qt a * W + wt a - wt b - 1) * qt a + Nt (-a) b - W := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have P := poly_va3 h0 ha h1 hb hW
  have e : (Ft a - qt a * W + wt a - wt b - 1) * qt a + Nt (-a) b - W =
      (1) * (-W*a^6*b^2 - W*a^6 - 3*W*a^4*b^2 - 3*W*a^4 - 3*W*a^2*b^2 - 3*W*a^2 - W*b^2 - W - a^6*b^2 + a^6*b + 7*a^5*b^2 + 4*a^5*b + 7*a^5 - 2*a^4*b^2 - a^4*b - 3*a^4 + 2*a^3*b^2 + 2*a^3 + 3*a^2*b^2 - a^2*b + 2*a^2 - a*b^2 - 4*a*b - a + b + 1) / ((1 - a ^ 2) * (1 - a ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt qt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos (by linarith : -a - b ≤ 0)]
    simp only [neg_sq]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by norm_num) P

theorem v6 : 0 ≤ (Ft a - qt a * W + wt a - wt b - 1) * qt b + Nt b (-a) - W := by
  obtain ⟨d1, d2, d3, d4⟩ := dens hW h0 ha h1 hb
  have P := poly_vb3 h0 ha h1 hb hW
  have e : (Ft a - qt a * W + wt a - wt b - 1) * qt b + Nt b (-a) - W =
      (1) * (-W*a^4*b^4 + W*a^4 - 4*W*a^3*b^3 - 4*W*a^3*b - 4*W*a*b^3 - 4*W*a*b + W*b^4 - W - a^4*b^4 + 7*a^4*b^3 + a^4*b^2 + 9*a^4*b + a^3*b^4 - a^3 + a^2*b^4 - a^2 - a*b^4 + a + b^3 - b^2 - b + 1) / ((1 - a ^ 2) * (1 - b ^ 2) * (1 + a ^ 2) * (1 + b ^ 2)) := by
    unfold wt Nt qt Ft
    rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg (by linarith : 0 ≤ b - -a)]
    simp only [neg_sq]
    field_simp
    ring
  rw [e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by norm_num) P
end

/-! ### One step along a row -/

/-- What is known about `X`, the offset beyond the clearance `wt t` that a wall forces: it is at
least 0 or at least `F - q r`, where `r` bounds the climb since the start of the row. -/
def Pushed (X t r : ℝ) : Prop := 0 ≤ X ∨ Ft t - |qt t| * r ≤ X

theorem Nt_zero (hW : W ^ 2 + 2 * W = 1) (h : |a| ≤ W) : W < Nt 0 a := by
  have h0 := (abs_nonneg a).trans h
  have hW1 : W < 1 := by nlinarith
  have k : a ^ 2 ≤ |a| := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have : 1 ≤ Nt 0 a := by
    unfold Nt
    rw [zero_mul, zero_sub, abs_neg, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- The nearly vertical side direction keeps two neighbours far enough apart. -/
theorem steep {q N C dx dy : ℝ} (hq : 0 ≤ q) (h0 : q = 0 → W < N) (hd : |dy| ≤ W)
    (k : 0 ≤ C * q + N - W) (h : N - |dy| ≤ q * dx) : 0 ≤ C + dx := by
  rcases hq.eq_or_lt with e | hq
  · have := h0 e.symm
    rw [← e] at h
    linarith
  · by_contra hc
    nlinarith [mul_pos hq (neg_pos.2 (not_le.1 hc))]

/-- Two tilts of the same sign. -/
theorem step_same (hW : W ^ 2 + 2 * W = 1) (h0 : 0 ≤ a) (ha : a ≤ W) (h1 : 0 ≤ b) (hb : b ≤ W)
    {X Y r s dx dy : ℝ} (hr : 0 ≤ r) (hr' : r ≤ W) (hs : 0 ≤ s) (hd : |dy| ≤ W) (hrs : r + dy ≤ s)
    (hrW : r + dy ≤ W) (hX : Pushed X a r) (hY : X + wt a - wt b + dx - 1 ≤ Y)
    (hsep : Apart a b dx dy ∨ Apart b a dx dy) : Pushed Y b s := by
  have qa := qt_nonneg hW h0 ha
  have qb := qt_nonneg hW h1 hb
  have fa : 0 ≤ Ft a := by rw [Ft_eq]; positivity
  have low : 0 ≤ X ∨ Ft a - qt a * r ≤ X := by
    unfold Pushed at hX; rwa [abs_of_nonneg qa] at hX
  have goal : 0 ≤ Y ∨ Ft b - qt b * s ≤ Y → Pushed Y b s := by
    unfold Pushed; rw [abs_of_nonneg qb]; exact id
  apply goal
  have hd' := abs_le.1 hd
  have crude : Ft a - qt a * W ≤ X := by
    have k : Ft a ≤ qt a * W := by rw [Ft_eq, mul_comm]; exact mul_le_mul_of_nonneg_left ha qa
    rcases low with h | h
    · linarith
    · linarith [mul_le_mul_of_nonneg_left hr' qa]
  have p1 := mul_le_mul_of_nonneg_left hrs qa
  have p2 := mul_nonneg qa hr
  have p3 := mul_le_mul_of_nonneg_left hrs qb
  have p4 := mul_nonneg qb hr
  have p5 := mul_nonneg qa hs
  have p6 := mul_nonneg qb hs
  rcases hsep with (h | h) | (h | h)
  · rcases le_total a b with hab | hab
    · have k := r1 hW h0 ha h1 hb hab
      have qab := qt_mono hW h0 hab hb
      have y : qt a * (b - s) ≤ Y := by
        rcases low with g | g
        · nlinarith
        · nlinarith
      rcases le_total s b with g | g
      · exact Or.inl ((mul_nonneg qa (by linarith)).trans y)
      · right
        rw [Ft_eq]
        nlinarith [mul_nonneg (sub_nonneg.2 qab) (sub_nonneg.2 g)]
    · have k := r2 hW h0 ha h1 hb hab
      have qab := qt_mono hW h1 hab ha
      right
      have t1 := mul_nonneg (sub_nonneg.2 qab) (sub_nonneg.2 hd'.2)
      have t2 := mul_nonneg (sub_nonneg.2 qab) (sub_nonneg.2 hrW)
      rcases low with g | g
      · nlinarith
      · nlinarith
  · left
    rw [abs_of_nonneg qa] at h
    have := steep qa (fun e => by
      have : a = 0 := qt_eq_zero hW (by rwa [abs_of_nonneg h0]) e
      rw [this]; exact Nt_zero hW (by rwa [abs_of_nonneg h1])) hd (by
        rcases le_total a b with hab | hab
        · exact v1 hW h0 ha h1 hb hab
        · exact v2 hW h0 ha h1 hb hab) h
    linarith
  · right
    rcases le_total a b with hab | hab
    · have k := r3 hW h0 ha h1 hb hab
      have qab := qt_mono hW h0 hab hb
      have t := mul_nonneg (sub_nonneg.2 qab) hr
      rcases low with g | g <;> nlinarith
    · have k := r3' hW h0 ha h1 hb hab
      have k' := r4 hW h0 ha h1 hb hab
      have qab := qt_mono hW h1 hab ha
      have t := mul_nonneg (sub_nonneg.2 qab) (sub_nonneg.2 hr')
      rcases low with g | g <;> nlinarith
  · left
    rw [abs_of_nonneg qb] at h
    have := steep qb (fun e => by
      have : b = 0 := qt_eq_zero hW (by rwa [abs_of_nonneg h1]) e
      rw [this]; exact Nt_zero hW (by rwa [abs_of_nonneg h0])) hd (by
        rcases le_total a b with hab | hab
        · exact v3 hW h0 ha h1 hb hab
        · exact v4 hW h0 ha h1 hb hab) h
    linarith

/-- Tilts of opposite signs: the first square has tilt `-a`. -/
theorem step_opp (hW : W ^ 2 + 2 * W = 1) (h0 : 0 ≤ a) (ha : a ≤ W) (h1 : 0 ≤ b) (hb : b ≤ W)
    {X Y r s dx dy : ℝ} (hr' : r ≤ W) (hd : |dy| ≤ W) (hds : dy ≤ s)
    (hrW : -W ≤ dy - r) (hX : Pushed X (-a) r) (hY : X + wt a - wt b + dx - 1 ≤ Y)
    (hsep : Apart (-a) b dx dy ∨ Apart b (-a) dx dy) : Pushed Y b s := by
  have qa := qt_nonneg hW h0 ha
  have qb := qt_nonneg hW h1 hb
  have fa : 0 ≤ Ft a := by rw [Ft_eq]; positivity
  have low : 0 ≤ X ∨ Ft a - qt a * r ≤ X := by
    unfold Pushed at hX; rwa [qt_neg, abs_neg, Ft_neg, abs_of_nonneg qa] at hX
  have goal : 0 ≤ Y ∨ Ft b - qt b * s ≤ Y → Pushed Y b s := by
    unfold Pushed; rw [abs_of_nonneg qb]; exact id
  apply goal
  have hd' := abs_le.1 hd
  have crude : Ft a - qt a * W ≤ X := by
    have k : Ft a ≤ qt a * W := by rw [Ft_eq, mul_comm]; exact mul_le_mul_of_nonneg_left ha qa
    rcases low with h | h
    · linarith
    · linarith [mul_le_mul_of_nonneg_left hr' qa]
  have hna : |(-a)| ≤ W := by rwa [abs_neg, abs_of_nonneg h0]
  rcases hsep with (h | h) | (h | h)
  · left
    have k := r5 hW h0 ha h1 hb
    rw [qt_neg] at h
    rcases low with g | g
    · nlinarith [mul_nonneg qa (by linarith : 0 ≤ dy + W)]
    · nlinarith [mul_nonneg qa (by linarith : 0 ≤ dy - r + W)]
  · left
    rw [qt_neg, abs_neg, abs_of_nonneg qa] at h
    have := steep qa (fun e => by
      have : a = 0 := qt_eq_zero hW (by rwa [abs_of_nonneg h0]) e
      rw [this, neg_zero]; exact Nt_zero hW (by rwa [abs_of_nonneg h1])) hd
        (v5 hW h0 ha h1 hb) h
    linarith
  · right
    have k := r6 hW h0 ha h1 hb
    have k' := r7 hW h0 ha h1 hb
    have t := mul_nonneg qb (sub_nonneg.2 hds)
    have t' := mul_nonneg qa (sub_nonneg.2 hr')
    rcases low with g | g <;> nlinarith
  · left
    rw [abs_of_nonneg qb] at h
    have := steep qb (fun e => by
      have : b = 0 := qt_eq_zero hW (by rwa [abs_of_nonneg h1]) e
      rw [this]; exact Nt_zero hW hna) hd (v6 hW h0 ha h1 hb) h
    linarith
/-! ### A whole row -/

theorem Pushed.neg {X t r : ℝ} (h : Pushed X (-t) r) : Pushed X t r := by
  unfold Pushed at *; rwa [qt_neg, abs_neg, Ft_neg] at h

theorem Apart.neg {p o dx dy : ℝ} (h : Apart p o dx dy) : Apart (-p) (-o) dx (-dy) := by
  unfold Apart at *; rwa [Nt_neg, qt_neg, neg_mul_neg, abs_neg, abs_neg]

theorem row_step (hW : W ^ 2 + 2 * W = 1) (ha : |a| ≤ W) (h1 : 0 ≤ b) (hb : b ≤ W)
    {X Y s dx y y' lo hi : ℝ} (l1 : lo ≤ y) (l2 : y ≤ hi) (l3 : hi - lo ≤ W) (l4 : y' - lo ≤ W)
    (l5 : hi - y' ≤ W) (up : 0 ≤ a → Pushed X a (y - lo)) (down : a ≤ 0 → Pushed X a (hi - y))
    (hs : 0 ≤ s) (hs' : y' - lo ≤ s) (hY : X + wt a - wt b + dx - 1 ≤ Y)
    (hsep : Apart a b dx (y' - y) ∨ Apart b a dx (y' - y)) : Pushed Y b s := by
  have hd : |y' - y| ≤ W := abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at ha
    exact step_same hW h ha h1 hb (sub_nonneg.2 l1) (by linarith) hs hd (by linarith) (by linarith)
      (up h) hY hsep
  · rw [abs_of_nonpos h] at ha
    refine step_opp hW (a := -a) (neg_nonneg.2 h) ha h1 hb (X := X) (dx := dx) (dy := y' - y) (r := hi - y) (by linarith) hd
      (by linarith) (by linarith) ?_ ?_ ?_
    · rw [neg_neg]; exact down h
    · rwa [wt_neg]
    · rwa [neg_neg]

/-- `r` bounds the climb from any of the squares `0, …, j` to square `j`, measured upwards for a
positive tilt and downwards for a negative one. -/
def Climb (y t : ℕ → ℝ) (j : ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ i ≤ j, (0 < t j → y j - y i ≤ r) ∧ (t j < 0 → y i - y j ≤ r)

/-- **The row rule.** Squares `0, …, m` stand in a row from a wall at 0, with heights in a window of
width `√2 - 1`. Then square `j` is at least `j + 1/2 + w + min 0 (F - q r)` from the wall. -/
theorem row {W : ℝ} (hW : W ^ 2 + 2 * W = 1) {m : ℕ} {x y t : ℕ → ℝ}
    (ht : ∀ i ≤ m, |t i| ≤ W) (hy : ∀ i ≤ m, ∀ j ≤ m, y i - y j ≤ W)
    (wall : 1 / 2 + wt (t 0) ≤ x 0)
    (hsep : ∀ i < m, Apart (t i) (t (i + 1)) (x (i + 1) - x i) (y (i + 1) - y i) ∨
      Apart (t (i + 1)) (t i) (x (i + 1) - x i) (y (i + 1) - y i)) :
    ∀ j ≤ m, ∀ r, Climb y t j r → Pushed (x j - (j + 1 / 2) - wt (t j)) (t j) r := by
  intro j
  induction j with
  | zero => intro _ r _; left; push_cast; linarith
  | succ j ih =>
    intro hj r hr
    have ih := ih (by omega)
    have h1 := ht j (by omega)
    have h2 := ht (j + 1) hj
    have hstep := hsep j (by omega)
    obtain ⟨lo, hlo, hmin⟩ := (Finset.range (j + 1)).exists_min_image y ⟨0, by simp⟩
    obtain ⟨hi, hhi, hmax⟩ := (Finset.range (j + 1)).exists_max_image y ⟨0, by simp⟩
    simp only [Finset.mem_range] at hlo hhi hmin hmax
    have e1 := hmin j (by omega)
    have e2 := hmax j (by omega)
    have e3 := hy hi (by omega) lo (by omega)
    have e4 := hy (j + 1) hj lo (by omega)
    have e5 := hy hi (by omega) (j + 1) hj
    have up : 0 ≤ t j → Pushed (x j - (j + 1 / 2) - wt (t j)) (t j) (y j - y lo) := fun h0 =>
      ih _ ⟨sub_nonneg.2 e1, fun i hi => ⟨fun _ => by linarith [hmin i (by omega)],
        fun h => absurd h (not_lt.2 h0)⟩⟩
    have down : t j ≤ 0 → Pushed (x j - (j + 1 / 2) - wt (t j)) (t j) (y hi - y j) := fun h0 =>
      ih _ ⟨sub_nonneg.2 e2, fun i hi => ⟨fun h => absurd h (not_lt.2 h0),
        fun _ => by linarith [hmax i (by omega)]⟩⟩
    have eY : x j - (j + 1 / 2) - wt (t j) + wt (t j) - wt (t (j + 1)) + (x (j + 1) - x j) - 1 ≤
        x (j + 1) - (((j + 1 : ℕ) : ℝ) + 1 / 2) - wt (t (j + 1)) := by push_cast; linarith
    rcases lt_trichotomy (t (j + 1)) 0 with h | h | h
    · rw [abs_of_neg h] at h2
      apply Pushed.neg
      refine row_step hW (a := -t j) (b := -t (j + 1)) (by rwa [abs_neg]) (by linarith) h2
        (y := -y j) (y' := -y (j + 1)) (lo := -y hi) (hi := -y lo) (neg_le_neg e2) (neg_le_neg e1)
        (by linarith) (by linarith) (by linarith) (fun h0 => ?_) (fun h0 => ?_) hr.1
        (by linarith [(hr.2 hi (by omega)).2 h]) (by rw [wt_neg, wt_neg]; exact eY) ?_
      · apply Pushed.neg
        rw [neg_neg, show -y j - -y hi = y hi - y j by ring]; exact down (by linarith)
      · apply Pushed.neg
        rw [neg_neg, show -y lo - -y j = y j - y lo by ring]; exact up (by linarith)
      · rw [show -y (j + 1) - -y j = -(y (j + 1) - y j) by ring]
        exact hstep.imp Apart.neg Apart.neg
    · have W0 := (abs_nonneg _).trans h1
      have := row_step hW h1 h.ge (by rw [h]; exact W0) e1 e2 e3 e4 e5 up down W0 e4 eY hstep
      unfold Pushed at *
      rw [h] at this ⊢
      simpa [qt, Ft] using this
    · rw [abs_of_pos h] at h2
      exact row_step hW h1 h.le h2 e1 e2 e3 e4 e5 up down hr.1 ((hr.2 lo (by omega)).1 h) eY hstep

/-- Every square of the row is pushed from the wall by at least half of `F`. -/
theorem row_half {W : ℝ} (hW : W ^ 2 + 2 * W = 1) {X t r : ℝ} (ht : |t| ≤ W) (hr : r ≤ W)
    (h : Pushed X t r) : Ft t / 2 ≤ X + wt t := by
  wlog h0 : 0 ≤ t generalizing t
  · have := this (t := -t) (by rwa [abs_neg]) (Pushed.neg (by rwa [neg_neg])) (by linarith)
    rwa [Ft_neg, wt_neg] at this
  rw [abs_of_nonneg h0] at ht
  have d := den_pos hW (show |t| ≤ W by rwa [abs_of_nonneg h0])
  have d' : 0 < 1 + t ^ 2 := by positivity
  have W0 := h0.trans ht
  have hW1 : W < 1 := by nlinarith
  have k1 : Ft t / 2 ≤ wt t := by
    unfold Ft wt
    rw [abs_of_nonneg h0, div_div, div_le_div_iff₀ (by positivity) d']
    nlinarith [mul_nonneg h0 h0, mul_nonneg h0 (sub_nonneg.2 ht), mul_nonneg (mul_nonneg h0 h0) h0]
  have k2 : 0 ≤ wt t + Ft t / 2 - qt t * W := by
    have e : wt t + Ft t / 2 - qt t * W =
        t * ((W - t) * (W + t - 2 * t ^ 2)) / ((1 - t ^ 2) * (1 + t ^ 2)) := by
      unfold Ft wt qt
      rw [abs_of_nonneg h0]
      field_simp
      linear_combination (-t) * hW
    rw [e]
    have : 0 ≤ W + t - 2 * t ^ 2 := by nlinarith
    have := sub_nonneg.2 ht
    positivity
  unfold Pushed at h
  rw [abs_of_nonneg (qt_nonneg hW h0 ht)] at h
  rcases h with h | h
  · linarith
  · nlinarith [mul_nonneg (qt_nonneg hW h0 ht) (sub_nonneg.2 hr)]
end
end Theory
