import Theory.Quarter
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Results 1 and 2: limits on how upright a packing can be

`|cos θ| - |sin θ|` in size is `cos t - sin t` for the tilt `t` in `[0, 45°]`, and
`|cos θ| + |sin θ|` is `cos t + sin t`. The container has side `L < m + 1`, so `m` is `k - 1`.
-/

namespace Theory

open Sq26 Finset MeasureTheory

/-- Intervals in `[0, L]`, at most `m` over any point, have total length at most `m L`. -/
theorem total_length {ι : Type} [Fintype ι] {m : ℕ} {L : ℝ} (hL : 0 ≤ L) (y l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hin : ∀ i, l i / 2 ≤ y i ∧ y i ≤ L - l i / 2)
    (hd : ∀ v, (univ.filter fun i => 2 * |v - y i| < l i).card ≤ m) : ∑ i, l i ≤ m * L := by
  classical
  let J : ι → Set ℝ := fun i => Set.Ioo (y i - l i / 2) (y i + l i / 2)
  have hJ : ∀ i v, v ∈ J i ↔ 2 * |v - y i| < l i := fun i v => by
    have : 2 * |v - y i| < l i ↔ |v - y i| < l i / 2 := by constructor <;> intro h <;> linarith
    rw [this, abs_lt]
    simp only [J, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h1 : ∑ i, volume (J i) = ∫⁻ v, ∑ i, (J i).indicator (fun _ => (1 : ENNReal)) v := by
    rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator measurableSet_Ioo]
    refine sum_congr rfl fun i _ => ?_
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_one]
  have h2 : ∀ v, ∑ i, (J i).indicator (fun _ => (1 : ENNReal)) v ≤
      (Set.Icc 0 L).indicator (fun _ => (m : ENNReal)) v := fun v => by
    have e : ∑ i, (J i).indicator (fun _ => (1 : ENNReal)) v =
        ((univ.filter fun i => 2 * |v - y i| < l i).card : ENNReal) := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hv : v ∈ J i
      · rw [Set.indicator_of_mem hv, ite_eq_left ((hJ i v).1 hv), Nat.cast_one]
      · rw [Set.indicator_of_notMem hv, ite_eq_right (fun h => hv ((hJ i v).2 h)), Nat.cast_zero]
    by_cases hv : v ∈ Set.Icc 0 L
    · rw [Set.indicator_of_mem hv, e]
      exact_mod_cast hd v
    · rw [Set.indicator_of_notMem hv]
      refine le_of_eq (sum_eq_zero fun i _ => Set.indicator_of_notMem (fun h => hv ?_) _)
      simp only [J, Set.mem_Ioo] at h
      constructor <;> linarith [(hin i).1, (hin i).2, h.1, h.2]
  have h3 := lintegral_mono (μ := volume) h2
  rw [← h1, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero] at h3
  have h4 : ∀ i, volume (J i) = ENNReal.ofReal (l i) := fun i => by
    simp only [J, Real.volume_Ioo]; congr 1; ring
  simp only [h4] at h3
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hl i), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m)] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg m) hL)).1 h3

/-- **Result 1, the upright budget.** -/
theorem budget {n m : ℕ} {L : ℝ} (hL : L < m + 1) (hL0 : 0 ≤ L) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) : ∑ i, |(|Real.cos (θ i)| - |Real.sin (θ i)|)| ≤ m * L := by
  choose z h1 h2 h3 using fun i => exists_turn (θ i)
  have Q := turn P z
  set φ := fun i => θ i + z i * (Real.pi / 2) with hφ
  have h1' : ∀ i, |Real.sin (φ i)| ≤ Real.cos (φ i) := h1
  have hs := fun i => abs_nonneg (Real.sin (φ i))
  have hc : ∀ i, 0 < Real.cos (φ i) := fun i => by
    have h4 := Real.cos_sq_add_sin_sq (φ i)
    have h5 := sq_abs (Real.sin (φ i))
    by_contra h6
    have h7 : Real.cos (φ i) = 0 := le_antisymm (not_lt.1 h6) ((hs i).trans (h1' i))
    have h8 : |Real.sin (φ i)| = 0 := le_antisymm (h7 ▸ h1' i) (hs i)
    rw [h8] at h5
    rw [h7, ← h5] at h4
    norm_num at h4
  rw [sum_congr rfl fun i _ => h3 i]
  refine total_length hL0 (fun i => (p i).2) (fun i => Real.cos (φ i) - |Real.sin (φ i)|)
    (fun i => sub_nonneg.2 (h1' i)) (fun i => ?_) fun v => ?_
  · obtain ⟨-, -, h4, h5⟩ := wall (Q.inside i)
    have := hs i
    constructor
    · have h4' : (Real.cos (φ i) + |Real.sin (φ i)|) / 2 ≤ (p i).2 := h4
      linarith
    · have h5' : (p i).2 ≤ L - (Real.cos (φ i) + |Real.sin (φ i)|) / 2 := h5
      linarith
  · refine lineY (v := v) Q hL hc _ fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    have := mul_le_mul_of_nonneg_right (Real.cos_le_one (φ i)) (hs i)
    change _ < Real.cos (φ i) * (1 - |Real.sin (φ i)|)
    linarith

/-- A mark `a L / (m + 1)`, `1 ≤ a ≤ m`, within half a step of a centre. -/
theorem near_mark {m : ℕ} {L x : ℝ} (hL : L < m + 1) (h1 : 1 / 2 ≤ x) (h2 : x ≤ L - 1 / 2) :
    ∃ a ∈ Icc 1 m, 2 * |a * (L / (m + 1)) - x| ≤ L / (m + 1) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hL0 : 0 < L := by linarith
  set d := L / (m + 1) with hd
  have hd0 : 0 < d := div_pos hL0 hm
  have hd1 : d < 1 := (div_lt_one hm).2 hL
  have hdm : (m + 1) * d = L := mul_div_cancel₀ _ hm.ne'
  have hx : 0 ≤ x / d := div_nonneg (by linarith) hd0.le
  have f1 := Nat.floor_le (add_nonneg hx (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have f2 := Nat.lt_floor_add_one (x / d + 1 / 2)
  set a := ⌊x / d + 1 / 2⌋₊
  have e : x / d * d = x := div_mul_cancel₀ _ hd0.ne'
  have g1 := mul_le_mul_of_nonneg_right f1 hd0.le
  have g2 := mul_lt_mul_of_pos_right f2 hd0
  rw [add_mul, e] at g1 g2
  refine ⟨a, mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · by_contra h
    have : a = 0 := by omega
    rw [this] at g2
    push_cast at g2
    linarith
  · by_contra h
    have h3 : (m : ℝ) + 1 ≤ a := by exact_mod_cast (by omega : m + 1 ≤ a)
    have := mul_le_mul_of_nonneg_right h3 hd0.le
    linarith
  · have : |a * d - x| ≤ d / 2 := by rw [abs_le]; constructor <;> linarith
    linarith

/-- The centre of a square in the board is at least 1/2 from each wall. -/
theorem centre_in {L θ : ℝ} {p : ℝ × ℝ} (h : unitSquare p θ ⊆ board L) :
    (1 / 2 ≤ p.1 ∧ p.1 ≤ L - 1 / 2) ∧ (1 / 2 ≤ p.2 ∧ p.2 ≤ L - 1 / 2) := by
  obtain ⟨z, h1, -, -⟩ := exists_turn θ
  rw [← (quarters p θ z).1] at h
  obtain ⟨a1, a2, a3, a4⟩ := wall h
  have hs := abs_nonneg (Real.sin (θ + z * (Real.pi / 2)))
  have h2 := Real.cos_sq_add_sin_sq (θ + z * (Real.pi / 2))
  have h3 := sq_abs (Real.sin (θ + z * (Real.pi / 2)))
  have h4 : 1 ≤ Real.cos (θ + z * (Real.pi / 2)) + |Real.sin (θ + z * (Real.pi / 2))| := by
    nlinarith [mul_nonneg (hs.trans h1) hs]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A point within `d / 2` of the centre in both coordinates is inside a square of small tilt. -/
theorem mark_in {d θ : ℝ} {p q : ℝ × ℝ} (h : (|Real.cos θ| + |Real.sin θ|) * d < 1)
    (u : 2 * |q.1 - p.1| ≤ d) (w : 2 * |q.2 - p.2| ≤ d) : q ∈ openSquare p θ := by
  have c0 := abs_nonneg (Real.cos θ)
  have s0 := abs_nonneg (Real.sin θ)
  have m1 := mul_le_mul_of_nonneg_right u c0
  have m2 := mul_le_mul_of_nonneg_right w c0
  have m3 := mul_le_mul_of_nonneg_right u s0
  have m4 := mul_le_mul_of_nonneg_right w s0
  constructor
  · change |(q.1 - p.1) * Real.cos θ + (q.2 - p.2) * Real.sin θ| < 1 / 2
    have := abs_add_le ((q.1 - p.1) * Real.cos θ) ((q.2 - p.2) * Real.sin θ)
    rw [abs_mul, abs_mul] at this
    linarith
  · change |-(q.1 - p.1) * Real.sin θ + (q.2 - p.2) * Real.cos θ| < 1 / 2
    have := abs_add_le (-(q.1 - p.1) * Real.sin θ) ((q.2 - p.2) * Real.cos θ)
    rw [abs_mul, abs_mul, abs_neg] at this
    linarith

/-- **Result 2.** At most `m²` squares have `cos t + sin t` below `(m + 1) / L`, for the tilt `t`. -/
theorem upright_count {n m : ℕ} {L : ℝ} (hL : L < m + 1) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) :
    (univ.filter fun i => (|Real.cos (θ i)| + |Real.sin (θ i)|) * L < m + 1).card ≤ m ^ 2 := by
  classical
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hin := fun i => centre_in (P.inside i)
  choose a ha ha' using fun i => near_mark hL (hin i).1.1 (hin i).1.2
  choose b hb hb' using fun i => near_mark hL (hin i).2.1 (hin i).2.2
  have key : ∀ i, (|Real.cos (θ i)| + |Real.sin (θ i)|) * L < m + 1 →
      ((a i : ℝ) * (L / (m + 1)), (b i : ℝ) * (L / (m + 1))) ∈ openSquare (p i) (θ i) := by
    intro i hi
    refine mark_in (d := L / (m + 1)) ?_ (ha' i) (hb' i)
    rw [← mul_div_assoc, div_lt_one hm]; exact hi
  have h := card_le_card_of_injOn (s := univ.filter fun i =>
      (|Real.cos (θ i)| + |Real.sin (θ i)|) * L < m + 1) (t := Icc 1 m ×ˢ Icc 1 m)
    (fun i => (a i, b i)) (fun i _ => by
      simp only [coe_product, Set.mem_prod, mem_coe]; exact ⟨ha i, hb i⟩)
    (fun i hi j hj hij => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
      by_contra hne
      have h1 := key i hi
      have h2 := key j hj
      simp only [Prod.mk.injEq] at hij
      rw [hij.1, hij.2] at h1
      exact Set.disjoint_left.1 (P.disjoint i j hne) h1 h2)
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, ← sq] at h
  exact h

/-- **Result 2, second half.** At least `n - m²` squares have `cos t + sin t` at least
`(m + 1) / L`. -/
theorem tilted_count {n m : ℕ} {L : ℝ} (hL : L < m + 1) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) :
    n ≤ m ^ 2 + (univ.filter fun i => m + 1 ≤ (|Real.cos (θ i)| + |Real.sin (θ i)|) * L).card := by
  have h := upright_count hL P
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    fun i => (|Real.cos (θ i)| + |Real.sin (θ i)|) * L < m + 1
  simp only [not_lt, card_univ, Fintype.card_fin] at h2
  omega

end Theory
