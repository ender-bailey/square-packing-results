import Theory.Push

/-!
# A tilted square among upright ones never pays

A tilted square has its centre at the origin and two middle
lines in each direction meet it on its slanted parts. The empty lengths next to it are treated corner
by corner: here the upper right one, with the line at height `α` and the line at `β`. Turning the
picture by a right angle gives the other corners, with other values of `α` and `β`.
-/

namespace Theory

open Sq26

/-- Where the upper line leaves the square, through the edge on `c x + s y = 1 / 2`. -/
noncomputable def exitX (c s α : ℝ) : ℝ := (1 / 2 - s * α) / c
/-- Where the right line leaves the square, through the same edge. -/
noncomputable def exitY (c s β : ℝ) : ℝ := (1 / 2 - c * β) / s

/-- The empty lengths `g` on the upper line and `h` on the right line, from the tilted square to its next
neighbours: `a` is the left edge of the one to the right, `b'` the lower edge of the one above. Each
neighbour is a wall, which lies beyond the other line, or an upright square with lower left corner
`(a, b)` or `(a', b')` that meets the line. Two such squares are the same or do not overlap. -/
structure CornerGaps (θ α β g h : ℝ) : Prop where
  exists_neighbours : ∃ a b a' b' : ℝ, 0 ≤ g ∧ 0 ≤ h ∧ g = a - exitX (Real.cos θ) (Real.sin θ) α ∧
    h = b' - exitY (Real.cos θ) (Real.sin θ) β ∧
    (β ≤ a ∨ α ≤ b' ∨ (b ≤ α ∧ α ≤ b + 1 ∧ a' ≤ β ∧ β ≤ a' + 1 ∧
      Disjoint (openSquare (0, 0) θ) (box (a + 1 / 2, b + 1 / 2)) ∧
      Disjoint (openSquare (0, 0) θ) (box (a' + 1 / 2, b' + 1 / 2)) ∧
      ((a = a' ∧ b = b') ∨
        Disjoint (box (a + 1 / 2, b + 1 / 2)) (box (a' + 1 / 2, b' + 1 / 2)))))

set_option maxHeartbeats 800000 in
-- one long case distinction
/-- **One corner** costs at least `(c β + s α - 1 / 2) / c`. -/
theorem corner_cost {θ α β g h : ℝ} (hs : 0 < Real.sin θ) (hsc : Real.sin θ ≤ Real.cos θ)
    (hα : α ≤ (Real.cos θ + Real.sin θ) / 2) (hβ : β ≤ (Real.cos θ + Real.sin θ) / 2)
    (H : CornerGaps θ α β g h) :
    (Real.cos θ * β + Real.sin θ * α - 1 / 2) / Real.cos θ ≤ g + h := by
  obtain ⟨a, b, a', b', g0, h0, hg, hh, H⟩ := H
  have hcs := Real.cos_sq_add_sin_sq θ
  have hc : 0 < Real.cos θ := hs.trans_le hsc
  set s := Real.sin θ with hsdef
  set c := Real.cos θ with hcdef
  set x₀ := exitX c s α with hx₀
  set y₀ := exitY c s β with hy₀
  have ex : c * x₀ + s * α = 1 / 2 := by rw [hx₀, exitX, mul_div_cancel₀ _ hc.ne']; ring
  have ey : c * β + s * y₀ = 1 / 2 := by rw [hy₀, exitY, mul_div_cancel₀ _ hs.ne']; ring
  rw [div_le_iff₀ hc]
  rcases le_or_gt (c * β + s * α - 1 / 2) 0 with hK | hK
  · exact hK.trans (by positivity)
  have K1 : c * β + s * α - 1 / 2 = c * (β - x₀) := by linear_combination ex
  have K2 : c * β + s * α - 1 / 2 = s * (α - y₀) := by linear_combination ey
  have hKs : c * β + s * α - 1 / 2 ≤ c * s := by nlinarith
  have dx : β - x₀ ≤ s := by
    rw [K1] at hKs; exact le_of_mul_le_mul_left hKs hc
  have dy : α - y₀ ≤ c := by
    rw [K2, mul_comm c s] at hKs; exact le_of_mul_le_mul_left hKs hs
  have s1 : s < 1 := by nlinarith
  have c1 : c < 1 := by nlinarith
  have hy1 : 0 < α - y₀ := by
    rw [K2] at hK; exact (mul_pos_iff_of_pos_left hs).1 hK
  -- one of the two lengths alone may be enough
  have byX : β ≤ a → c * β + s * α - 1 / 2 ≤ (g + h) * c := fun h1 => by
    rw [K1, hg]; nlinarith [mul_nonneg h0 hc.le]
  have byY : α ≤ b' → c * β + s * α - 1 / 2 ≤ (g + h) * c := fun h1 => by
    rw [K2, hh]; nlinarith [mul_nonneg g0 hc.le, mul_le_mul_of_nonneg_right hsc hy1.le]
  rcases H with H | H | ⟨h1, h2, h3, h4, h5, -, h6⟩
  · exact byX H
  · exact byY H
  rcases le_or_gt β a with h7 | h7
  · exact byX h7
  rcases h6 with ⟨rfl, rfl⟩ | h6
  · -- one square is both neighbours: its corner is not behind the edge
    have key : 1 / 2 ≤ c * a + s * b := by
      by_contra hlt
      rw [not_le] at hlt
      have xa : x₀ ≤ a := by linarith
      -- a point just inside, next to the edge at `x = a`
      obtain ⟨y, hy⟩ : ∃ y, c * a + s * y = 1 / 2 :=
        ⟨(1 / 2 - c * a) / s, by rw [mul_div_cancel₀ _ hs.ne']; ring⟩
      have yb : b < y := by
        have : s * b < s * y := by linarith
        exact lt_of_mul_lt_mul_left this hs.le
      have yα : y ≤ α := by
        have : s * y ≤ s * α := by nlinarith
        exact le_of_mul_le_mul_left this hs
      have yy : y₀ < y := by
        have : s * y₀ < s * y := by nlinarith
        exact lt_of_mul_lt_mul_left this hs.le
      -- the other coordinate on the edge lies strictly above its lower end
      have low : -(1 / 2) < -a * s + y * c := by
        have e : -β * s + y₀ * c ≥ -(1 / 2) := by
          have : s * (-β * s + y₀ * c + 1 / 2) = (c + s) / 2 - β := by
            linear_combination c * ey - β * hcs
          have h8 : 0 ≤ s * (-β * s + y₀ * c + 1 / 2) := by rw [this]; linarith
          have := nonneg_of_mul_nonneg_right h8 hs
          linarith
        nlinarith [mul_pos hs (sub_pos.2 h7), mul_pos hc (sub_pos.2 yy)]
      have high : -a * s + y * c ≤ 1 / 2 := by
        have : c * (-a * s + y * c - 1 / 2) = y - (c + s) / 2 := by
          linear_combination -s * hy + y * hcs
        have h8 : c * (-a * s + y * c - 1 / 2) ≤ 0 := by rw [this]; linarith
        have := nonpos_of_mul_nonpos_right h8 hc
        linarith
      obtain ⟨e, e0, e1⟩ : ∃ e : ℝ, 0 < e ∧ e < min (min (y - b) (-a * s + y * c + 1 / 2)) (1 / 2) := by
        refine exists_between ?_
        exact lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
      obtain ⟨e2, e3⟩ := lt_min_iff.1 e1
      obtain ⟨e4, e5⟩ := lt_min_iff.1 e2
      have q1 := mul_pos (mul_pos hs hc) e0
      have q2 := mul_pos (mul_pos hs hs) e0
      have q3 := mul_pos (mul_pos hc hc) e0
      have q4 : s * s * e + c * c * e = e := by linear_combination e * hcs
      have q5 := mul_lt_mul_of_pos_right s1 e0
      have q6 := mul_lt_mul_of_pos_right c1 e0
      have q7 := mul_pos hs e0
      have q8 := mul_pos hc e0
      have q9 : s * c * e < e := by
        have := mul_lt_mul_of_pos_left c1 hs
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : s * c ≤ s) e0.le) (by linarith)
      have in1 : (a + s * e / 2, y - c * e) ∈ openSquare (0, 0) θ := by
        constructor
        · have : ucoord (0, 0) θ (a + s * e / 2, y - c * e) = 1 / 2 - s * c * e / 2 := by
            simp only [ucoord]; rw [← hcdef, ← hsdef]; linear_combination hy
          rw [this, abs_lt]; constructor <;> linarith
        · have : vcoord (0, 0) θ (a + s * e / 2, y - c * e) =
              -a * s + y * c - s * s * e / 2 - c * c * e := by
            simp only [vcoord]; rw [← hcdef, ← hsdef]; ring
          rw [this, abs_lt]; constructor <;> linarith
      have in2 : (a + s * e / 2, y - c * e) ∈ box (a + 1 / 2, b + 1 / 2) := by
        constructor <;> rw [abs_lt] <;> constructor <;> dsimp only <;> linarith
      exact Set.disjoint_left.1 h5 in1 in2
    rw [K1, hg, hh]
    -- `a + b ≥ β + y₀`, because `c ≥ s` and `a ≤ β`
    have h8 : β + y₀ ≤ a + b := by
      have := mul_le_mul_of_nonneg_right hsc (sub_pos.2 h7).le
      have : s * (β + y₀) ≤ s * (a + b) := by linarith
      exact le_of_mul_le_mul_left this hs
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hc.le
  · rcases boxes_apart h6 with h8 | h8 <;> dsimp only at h8 <;> rcases le_abs.1 h8 with h9 | h9
    · linarith
    · linarith
    · linarith
    · exact byY (by linarith)

theorem square_flip (θ : ℝ) {z : ℝ × ℝ} (h : z ∈ openSquare (0, 0) (Real.pi / 2 - θ)) :
    (z.2, z.1) ∈ openSquare (0, 0) θ := by
  obtain ⟨h1, h2⟩ := h
  simp only [ucoord, vcoord, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at h1 h2
  constructor
  · simp only [ucoord]; convert h1 using 2; ring
  · simp only [vcoord]; rw [← abs_neg]; convert h2 using 2; ring

/-- The same corner, mirrored at the diagonal. -/
theorem CornerGaps.flip {θ α β g h : ℝ} (H : CornerGaps θ α β g h) :
    CornerGaps (Real.pi / 2 - θ) β α h g := by
  obtain ⟨a, b, a', b', g0, h0, hg, hh, H⟩ := H
  refine ⟨b', a', b, a, h0, g0, ?_, ?_, ?_⟩
  · rw [hh, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; rfl
  · rw [hg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; rfl
  have swapped : ∀ {S T : Set (ℝ × ℝ)} {u v : ℝ}, (∀ z ∈ S, (z.2, z.1) ∈ T) →
      Disjoint T (box (u, v)) → Disjoint S (box (v, u)) := fun h1 h2 =>
    Set.disjoint_left.2 fun z z1 z2 => Set.disjoint_left.1 h2 (h1 z z1) z2.symm
  rcases H with H | H | ⟨h1, h2, h3, h4, h5, h5', h6⟩
  · exact .inr (.inl H)
  · exact .inl H
  refine .inr (.inr ⟨h3, h4, h1, h2, swapped (fun z => square_flip θ) h5',
    swapped (fun z => square_flip θ) h5, ?_⟩)
  rcases h6 with ⟨rfl, rfl⟩ | h6
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (swapped (fun z hz => hz.symm) h6.symm)

/-- `corner_cost` for any tilt between 0° and 90°. -/
theorem corner_cost_max {θ α β g h : ℝ} (hs : 0 < Real.sin θ) (hc : 0 < Real.cos θ)
    (hα : α ≤ (Real.cos θ + Real.sin θ) / 2) (hβ : β ≤ (Real.cos θ + Real.sin θ) / 2)
    (H : CornerGaps θ α β g h) :
    Real.cos θ * β + Real.sin θ * α - 1 / 2 ≤ (g + h) * max (Real.cos θ) (Real.sin θ) := by
  rcases le_total (Real.sin θ) (Real.cos θ) with hsc | hsc
  · rw [max_eq_left hsc, ← div_le_iff₀ hc]
    exact corner_cost hs hsc hα hβ H
  · have := corner_cost (θ := Real.pi / 2 - θ) (by rwa [Real.sin_pi_div_two_sub])
      (by rwa [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub])
      (by rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; linarith)
      (by rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; linarith) H.flip
    rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, div_le_iff₀ hs] at this
    rw [max_eq_right hsc]
    linarith

/-- **Theorem 4.** The four corners of a square with two lines in each direction on its slanted parts,
all with upright neighbours or walls, cost at least `2 (w - 1) / cos θ` in empty length, where
`w = cos θ + sin θ`. For `w > 1` that is `(w + 1) / cos θ` times the `2 (w - 1) / (w + 1)` that the
square saves. -/
theorem lone_square {θ α β : ℝ} (hs : 0 < Real.sin θ) (hsc : Real.sin θ ≤ Real.cos θ)
    (hα : |α - 1 / 2| ≤ (Real.cos θ + Real.sin θ - 1) / 2)
    (hβ : |β - 1 / 2| ≤ (Real.cos θ + Real.sin θ - 1) / 2) {g h : Fin 4 → ℝ}
    (h0 : CornerGaps θ α β (g 0) (h 0)) (h1 : CornerGaps θ (1 - β) α (g 1) (h 1))
    (h2 : CornerGaps θ (1 - α) (1 - β) (g 2) (h 2)) (h3 : CornerGaps θ β (1 - α) (g 3) (h 3)) :
    2 * (Real.cos θ + Real.sin θ - 1) / Real.cos θ ≤ ∑ i, (g i + h i) := by
  have hc : 0 < Real.cos θ := hs.trans_le hsc
  obtain ⟨a1, a2⟩ := abs_le.1 hα
  obtain ⟨b1, b2⟩ := abs_le.1 hβ
  have k0 := corner_cost hs hsc (by linarith) (by linarith) h0
  have k1 := corner_cost hs hsc (by linarith) (by linarith) h1
  have k2 := corner_cost hs hsc (by linarith) (by linarith) h2
  have k3 := corner_cost hs hsc (by linarith) (by linarith) h3
  have e : 2 * (Real.cos θ + Real.sin θ - 1) / Real.cos θ =
      (Real.cos θ * β + Real.sin θ * α - 1 / 2) / Real.cos θ +
      (Real.cos θ * α + Real.sin θ * (1 - β) - 1 / 2) / Real.cos θ +
      (Real.cos θ * (1 - β) + Real.sin θ * (1 - α) - 1 / 2) / Real.cos θ +
      (Real.cos θ * (1 - α) + Real.sin θ * β - 1 / 2) / Real.cos θ := by
    rw [← add_div, ← add_div, ← add_div]; congr 1; ring
  rw [e, Fin.sum_univ_four]
  linarith

end Theory
