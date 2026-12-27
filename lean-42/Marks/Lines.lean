import Marks.Pair

/-! Seven squares cannot all cut long chords from one line. -/

namespace Marks

open SqCheck MeasureTheory

noncomputable section

/-- The part of the line at offset `o` from the centre that lies in the open square. -/
theorem chord_core {c s o l : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (h1 : c * c + s * s = 1) (hl : l ≤ 1)
    (ho : 2 * |o| < c + s - 2 * l * (c * s)) :
    ∃ lo hi : ℝ, l ≤ hi - lo ∧
      ∀ t, lo < t → t < hi → |o * c + t * s| < 1 / 2 ∧ |-(o * s) + t * c| < 1 / 2 := by
  have o1 := le_abs_self o
  have o2 := neg_abs_le o
  have hc1 : c ≤ 1 := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  rcases hs.eq_or_lt with h0 | hs0
  · -- upright square
    subst h0
    have : c = 1 := by nlinarith
    subst this
    refine ⟨-(1 / 2), 1 / 2, by linarith, fun t h2 h3 => ?_⟩
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  rcases hc.eq_or_lt with h0 | hc0
  · subst h0
    have : s = 1 := by nlinarith
    subst this
    refine ⟨-(1 / 2), 1 / 2, by linarith, fun t h2 h3 => ?_⟩
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  refine ⟨max ((-(1 / 2) - o * c) / s) ((-(1 / 2) + o * s) / c),
    min ((1 / 2 - o * c) / s) ((1 / 2 + o * s) / c), ?_, ?_⟩
  · have a1 : l ≤ (1 / 2 - o * c) / s - (-(1 / 2) - o * c) / s := by
      rw [← sub_div, le_div_iff₀ hs0]; nlinarith
    have a2 : l ≤ (1 / 2 + o * s) / c - (-(1 / 2) + o * s) / c := by
      rw [← sub_div, le_div_iff₀ hc0]; nlinarith
    have a3 : l ≤ (1 / 2 - o * c) / s - (-(1 / 2) + o * s) / c := by
      rw [div_sub_div _ _ hs0.ne' hc0.ne', le_div_iff₀ (mul_pos hs0 hc0)]
      have : (1 / 2 - o * c) * c - s * (-(1 / 2) + o * s) = (c + s) / 2 - o := by
        linear_combination (-o) * h1
      rw [this]; nlinarith
    have a4 : l ≤ (1 / 2 + o * s) / c - (-(1 / 2) - o * c) / s := by
      rw [div_sub_div _ _ hc0.ne' hs0.ne', le_div_iff₀ (mul_pos hc0 hs0)]
      have : (1 / 2 + o * s) * s - c * (-(1 / 2) - o * c) = (c + s) / 2 + o := by
        linear_combination o * h1
      rw [this]; nlinarith
    rcases min_choice ((1 / 2 - o * c) / s) ((1 / 2 + o * s) / c) with h | h <;>
      rcases max_choice ((-(1 / 2) - o * c) / s) ((-(1 / 2) + o * s) / c) with h' | h' <;>
      rw [h, h'] <;> assumption
  · intro t h2 h3
    rw [max_lt_iff, div_lt_iff₀ hs0, div_lt_iff₀ hc0] at h2
    rw [lt_min_iff, lt_div_iff₀ hs0, lt_div_iff₀ hc0] at h3
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- Coordinate `ax` of a point, and the point with that coordinate `v` and the other `t`. -/
def co (ax : ℕ) (z : ℝ × ℝ) : ℝ := if ax == 0 then z.1 else z.2
def on (ax : ℕ) (v t : ℝ) : ℝ × ℝ := if ax == 0 then (v, t) else (t, v)

/-- A square at angle `θ` cuts an interval of length `l` from the line at `v`. -/
theorem chord {c : ℝ × ℝ} {θ v l : ℝ} (ax : ℕ) (h0 : 0 ≤ Real.cos θ) (h1 : 0 ≤ Real.sin θ)
    (hl : l ≤ 1) (hv : 2 * |v - co ax c| <
      Real.cos θ + Real.sin θ - 2 * l * (Real.cos θ * Real.sin θ)) :
    ∃ lo hi : ℝ, l ≤ hi - lo ∧ ∀ t, lo < t → t < hi → on ax v t ∈ Sq26.openSquare c θ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  by_cases hax : (ax == 0) = true
  · simp only [co, hax, ite_true] at hv
    obtain ⟨lo, hi, h2, h3⟩ := chord_core h0 h1 (by linarith) hl hv
    refine ⟨c.2 + lo, c.2 + hi, by linarith, fun t h4 h5 => ?_⟩
    obtain ⟨h6, h7⟩ := h3 (t - c.2) (by linarith) (by linarith)
    simp only [on, hax, ite_true]
    refine ⟨?_, ?_⟩
    · simpa [Sq26.ucoord] using h6
    · have e : Sq26.vcoord c θ (v, t) = -((v - c.1) * Real.sin θ) + (t - c.2) * Real.cos θ := by
        simp only [Sq26.vcoord]; ring
      rw [e]; exact h7
  · simp only [co, hax] at hv
    obtain ⟨lo, hi, h2, h3⟩ := chord_core (o := v - c.2) h1 h0 (by linarith) hl
      (by simp only [Bool.false_eq_true, ite_false] at hv; linarith)
    refine ⟨c.1 + lo, c.1 + hi, by linarith, fun t h4 h5 => ?_⟩
    obtain ⟨h6, h7⟩ := h3 (t - c.1) (by linarith) (by linarith)
    simp only [on, hax]
    refine ⟨?_, ?_⟩
    · have e : Sq26.ucoord c θ (t, v) = (v - c.2) * Real.sin θ + (t - c.1) * Real.cos θ := by
        simp only [Sq26.ucoord]; ring
      simpa [e] using h6
    · have e : Sq26.vcoord c θ (t, v) = -(-((v - c.2) * Real.cos θ) + (t - c.1) * Real.sin θ) := by
        simp only [Sq26.vcoord]; ring
      have : |Sq26.vcoord c θ (t, v)| < 1 / 2 := by rw [e, abs_neg]; exact h7
      simpa using this

/-- Disjoint intervals of length at least `l` in `[0, L]`. -/
theorem intervals_fit {ι : Type} (T : Finset ι) {lo hi : ι → ℝ} {l L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ i ∈ T, l ≤ hi i - lo i) (hin : ∀ i ∈ T, ∀ t, lo i < t → t < hi i → 0 ≤ t ∧ t ≤ L)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ t, lo i < t → t < hi i → lo j < t → t < hi j → False) :
    (T.card : ℝ) * l ≤ L := by
  classical
  by_cases hl0 : l ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) T.card) hl0
    linarith
  rw [not_le] at hl0
  have hsub : (⋃ i ∈ T, Set.Ioo (lo i) (hi i)) ⊆ Set.Icc 0 L := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨i, hi', h1, h2⟩ := ht
    exact hin i hi' t h1 h2
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset (fun i hi' j hj hij => by
      rw [Function.onFun, Set.disjoint_left]
      rintro t ⟨h1, h2⟩ ⟨h3, h4⟩
      exact hd i hi' j hj hij t h1 h2 h3 h4) (fun i _ => measurableSet_Ioo)] at hvol
  simp only [Real.volume_Ioo, Real.volume_Icc, sub_zero] at hvol
  have h1 : ∑ i ∈ T, ENNReal.ofReal l ≤ ∑ i ∈ T, ENNReal.ofReal (hi i - lo i) :=
    Finset.sum_le_sum fun i hi' => ENNReal.ofReal_le_ofReal (hl i hi')
  have h2 := h1.trans hvol
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hL).1 h2

section

variable {e : Env} (h : EnvOK e)
include h

theorem EnvOK.len_gt : e.L.toR < e.seats * ((chordLen e.L e.seats : ℕ) / (S : ℝ)) := by
  have hd : (0 : ℝ) < e.L.d := by exact_mod_cast h.L_d
  have hS : (0 : ℝ) < S := by norm_num [S]
  have h7 : (0 : ℤ) < e.seats * e.L.d :=
    mul_pos (by exact_mod_cast h.seats) h.L_d
  have hq : 0 ≤ (e.L.n * S) / (e.seats * e.L.d) :=
    Int.ediv_nonneg (mul_nonneg h.L_n.le (by positivity)) h7.le
  have hc : ((chordLen e.L e.seats : ℕ) : ℤ) = (e.L.n * S) / (e.seats * e.L.d) + 1 := by
    unfold chordLen; push_cast; rw [Int.toNat_of_nonneg hq]
  have hlt := Int.lt_ediv_add_one_mul_self (e.L.n * S) h7
  rw [← hc] at hlt
  have hlt' : (e.L.n : ℝ) * S < (chordLen e.L e.seats : ℕ) * (e.seats * e.L.d) := by exact_mod_cast hlt
  unfold Frac.toR
  rw [div_lt_iff₀ hd]
  have : (e.seats : ℝ) * (((chordLen e.L e.seats : ℕ) : ℝ) / S) * e.L.d = (chordLen e.L e.seats : ℕ) * (e.seats * e.L.d) / S := by ring
  rw [this, lt_div_iff₀ hS]
  exact hlt'

/-- Within `dep` of the centre, a line cuts a long chord. -/
theorem EnvOK.dep_sound {a : ℕ} (ha : a < e.geo.K) {θ : ℝ} (hθ : InBinA e.geo a θ)
    (h0 : 0 ≤ Real.cos θ) (h1 : 0 ≤ Real.sin θ) :
    2 * ((e.dep.getD a 0 : ℕ) / (S : ℝ)) < Real.cos θ + Real.sin θ -
      2 * ((chordLen e.L e.seats : ℕ) / (S : ℝ)) * (Real.cos θ * Real.sin θ) := by
  obtain ⟨α, β, hθ⟩ := h.arc hθ
  have hS : (0 : ℝ) < S := by norm_num [S]
  have hdep := h.dep a ha
  have hk := h.kap_bound ha hθ
  simp only [depOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hdep
  obtain ⟨⟨⟨p1, q1⟩, d1⟩, ⟨⟨p2, q2⟩, d2⟩⟩ := hdep
  set κ : ℝ := ((e.kap.getD a 0 : ℕ) : ℝ) with hκ
  set l : ℝ := ((chordLen e.L e.seats : ℕ) : ℝ) / S with hl
  set D : ℝ := ((e.dep.getD a 0 : ℕ) : ℝ) / S with hD
  have hl2 : 1 ≤ 2 * l := by
    have : (S : ℝ) ≤ 2 * (chordLen e.L e.seats : ℕ) := by exact_mod_cast h.len2
    rw [hl, ← mul_div_assoc, le_div_iff₀ hS]; linarith
  -- `f` on the values at the two ends
  have conv : ∀ k, 0 < 2 * (e.kap.getD a 0 : ℤ) * e.R k →
      2 * (e.kap.getD a 0 : ℤ) * e.R k ≤ ((e.U k).1 + (e.U k).2) * S →
      2 * (e.dep.getD a 0 : ℤ) * ((2 * (e.kap.getD a 0 : ℤ) * e.R k) * (2 * (e.kap.getD a 0 : ℤ) * e.R k)) <
        S * (((e.U k).1 + (e.U k).2) * S * (2 * (e.kap.getD a 0 : ℤ) * e.R k)) -
        chordLen e.L e.seats * (((e.U k).1 + (e.U k).2) * S * (((e.U k).1 + (e.U k).2) * S) -
          (2 * (e.kap.getD a 0 : ℤ) * e.R k) * (2 * (e.kap.getD a 0 : ℤ) * e.R k)) →
      ∃ u : ℝ, u * (2 * κ) = ((e.U k).1 / e.R k + (e.U k).2 / e.R k) * S ∧ 1 ≤ u ∧
        2 * D < u - l * (u * u - 1) := by
    intro k hp hq hd
    have hp' : (0 : ℝ) < 2 * κ * e.R k := by rw [hκ]; exact_mod_cast hp
    have hq' : 2 * κ * e.R k ≤ (((e.U k).1 : ℝ) + (e.U k).2) * S := by rw [hκ]; exact_mod_cast hq
    have hd' : 2 * ((e.dep.getD a 0 : ℕ) : ℝ) * ((2 * κ * e.R k) * (2 * κ * e.R k)) <
        S * ((((e.U k).1 : ℝ) + (e.U k).2) * S * (2 * κ * e.R k)) -
        (chordLen e.L e.seats : ℕ) * ((((e.U k).1 : ℝ) + (e.U k).2) * S * ((((e.U k).1 : ℝ) + (e.U k).2) * S) -
          (2 * κ * e.R k) * (2 * κ * e.R k)) := by rw [hκ]; exact_mod_cast hd
    set d : ℝ := 2 * κ * e.R k with hdd
    set n : ℝ := (((e.U k).1 : ℝ) + (e.U k).2) * S with hn
    have hRne : (e.R k : ℝ) ≠ 0 := by
      intro h0; rw [hdd, h0, mul_zero] at hp'; exact lt_irrefl _ hp'
    refine ⟨n / d, ?_, (one_le_div hp').2 hq', ?_⟩
    · have hκne : κ ≠ 0 := by
        intro h0; rw [hdd, h0] at hp'; simp at hp'
      rw [hn, hdd]; field_simp
    · have e1 : 2 * D = 2 * ((e.dep.getD a 0 : ℕ) : ℝ) * (d * d) / (S * (d * d)) := by
        rw [hD]; field_simp
      have e2 : n / d - l * (n / d * (n / d) - 1) =
          (S * (n * d) - (chordLen e.L e.seats : ℕ) * (n * n - d * d)) / (S * (d * d)) := by
        rw [hl]; field_simp
      rw [e1, e2]
      exact div_lt_div_of_pos_right hd' (by positivity)
  obtain ⟨u1, a1, b1, c1⟩ := conv a p1 q1 d1
  obtain ⟨u2, a2, b2, c2⟩ := conv (a + 1) p2 q2 d2
  obtain ⟨U, hU1, hU2, hU3, hU4⟩ : ∃ U, u1 ≤ U ∧ u2 ≤ U ∧ 1 ≤ U ∧ 2 * D < U - l * (U * U - 1) := by
    rcases le_total u1 u2 with h | h
    · exact ⟨u2, h, le_rfl, b2, c2⟩
    · exact ⟨u1, le_rfl, h, b1, c1⟩
  set u := Real.cos θ + Real.sin θ with hu
  have hcs := Real.cos_sq_add_sin_sq θ
  have hprod : 2 * (Real.cos θ * Real.sin θ) = u * u - 1 := by rw [hu]; linarith
  have hu1 : 1 ≤ u := by nlinarith [mul_nonneg h0 h1]
  have huU : u ≤ U := by
    have e1 : u * S = α * (u1 * (2 * κ)) + β * (u2 * (2 * κ)) := by
      rw [a1, a2, hu, hθ.c, hθ.s]; ring
    have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have m1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU1 (by positivity : 0 ≤ 2 * κ)) hθ.a0
    have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU2 (by positivity : 0 ≤ 2 * κ)) hθ.b0
    have m3 := mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ 2 * U)
    have : u * S ≤ U * S := by rw [e1]; nlinarith
    exact le_of_mul_le_mul_right this hS
  have fin : u - l * (u * u - 1) - (U - l * (U * U - 1)) = (U - u) * (l * (U + u) - 1) := by ring
  have : 0 ≤ (U - u) * (l * (U + u) - 1) := mul_nonneg (by linarith) (by nlinarith)
  have e3 : 2 * l * (Real.cos θ * Real.sin θ) = l * (u * u - 1) := by rw [← hprod]; ring
  rw [e3]
  linarith

/-- `seats` squares cannot all come within `dep` of one line. -/
theorem EnvOK.seven {ι : Type} (T : Finset ι) (hT : T.card = e.seats) {c : ι → ℝ × ℝ} {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2)
    (hwall : ∀ i ∈ T, Sq26.unitSquare (c i) (θ i) ⊆ Sq26.board e.L.toR)
    (hdis : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      Disjoint (Sq26.openSquare (c i) (θ i)) (Sq26.openSquare (c j) (θ j)))
    (ax : ℕ) (v : ℝ) (hv : ∀ i ∈ T, ∃ a, a < e.geo.K ∧ InBinA e.geo a (θ i) ∧
      |co ax (lat (c i)) - v| ≤ (e.dep.getD a 0 : ℕ)) : False := by
  have hS : (0 : ℝ) < S := by norm_num [S]
  have hl1 : ((chordLen e.L e.seats : ℕ) : ℝ) / S ≤ 1 := (div_le_one hS).2 (by exact_mod_cast h.len)
  have key : ∀ i, ∃ lo hi : ℝ, i ∈ T → ((chordLen e.L e.seats : ℕ) : ℝ) / S ≤ hi - lo ∧
      ∀ t, lo < t → t < hi → on ax (v / S) t ∈ Sq26.openSquare (c i) (θ i) := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨a, ha, hb, hd⟩ := hv i hi
      obtain ⟨t0, t1⟩ := hθ i
      have c0 := Real.cos_nonneg_of_mem_Icc (x := θ i) ⟨by linarith, t1⟩
      have s0 := Real.sin_nonneg_of_nonneg_of_le_pi t0 (by linarith [Real.pi_pos])
      have hdep := h.dep_sound ha hb c0 s0
      have hco : co ax (lat (c i)) = S * co ax (c i) := by
        unfold co lat; split <;> rfl
      have hoff : |v / S - co ax (c i)| ≤ ((e.dep.getD a 0 : ℕ) : ℝ) / S := by
        rw [le_div_iff₀ hS, ← abs_of_pos hS, ← abs_mul, abs_of_pos hS, sub_mul,
          div_mul_cancel₀ _ hS.ne', abs_sub_comm, mul_comm (co ax (c i)), ← hco]
        exact hd
      obtain ⟨lo, hi', h1, h2⟩ := chord ax c0 s0 hl1
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hoff (by norm_num)) hdep)
      exact ⟨lo, hi', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun hi' => absurd hi' hi⟩
  choose lo hi hk using key
  have hfit := intervals_fit T (lo := lo) (hi := hi) (l := ((chordLen e.L e.seats : ℕ) : ℝ) / S)
    (L := e.L.toR)
    (div_nonneg (by exact_mod_cast h.L_n.le) (by exact_mod_cast h.L_d.le))
    (fun i hi' => (hk i hi').1)
    (fun i hi' t h1 h2 => by
      have hm := (hk i hi').2 t h1 h2
      have hm' : on ax (v / S) t ∈ Sq26.unitSquare (c i) (θ i) := ⟨hm.1.le, hm.2.le⟩
      obtain ⟨b1, b2, b3, b4⟩ := hwall i hi' hm'
      unfold on at b1 b2 b3 b4
      by_cases hax : (ax == 0) = true
      · simp only [hax, ite_true] at b3 b4; exact ⟨b3, b4⟩
      · simp only [hax] at b1 b2; exact ⟨by simpa using b1, by simpa using b2⟩)
    (fun i hi' j hj hij t h1 h2 h3 h4 =>
      Set.disjoint_left.1 (hdis i hi' j hj hij) ((hk i hi').2 t h1 h2) ((hk j hj).2 t h3 h4))
  rw [hT] at hfit
  have := h.len_gt
  push_cast at hfit
  linarith

end

end

end Marks
