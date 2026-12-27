import Theory.Middle

/-!
# A block saves only at its corners

An `M` by `N` block of tilted squares saves
an amount that depends only on where its four corners lie between the middle lines. So it saves at most
`1 / (4 sin t cos t)`, however many squares it has.

The chord is a sum of four absolute values, one for each corner,
and `∑ |i - w|` over whole numbers `i` has a closed form.
-/

namespace Theory

open Sq26 Finset MeasureTheory

/-- The product of the two distances from `w` to the whole numbers around it. -/
noncomputable def bump (w : ℝ) : ℝ := Int.fract w * (1 - Int.fract w)

theorem bump_nonneg (w : ℝ) : 0 ≤ bump w :=
  mul_nonneg (Int.fract_nonneg w) (sub_nonneg.2 (Int.fract_lt_one w).le)

theorem bump_le (w : ℝ) : bump w ≤ 1 / 4 := by
  unfold bump; nlinarith [sq_nonneg (Int.fract w - 1 / 2)]

/-- The sum of the distances from `w` to `0, 1, ..., n`. -/
theorem sum_abs {w : ℝ} (h0 : 0 ≤ w) {n : ℕ} (hn : w ≤ n) :
    ∑ i ∈ range (n + 1), |(i : ℝ) - w| = w ^ 2 + bump w + n * (n + 1) / 2 - n * w := by
  have f0 := Nat.floor_le h0
  have f1 := Nat.lt_floor_add_one w
  have e : Int.fract w = w - ⌊w⌋₊ := by rw [Int.fract, natCast_floor_eq_intCast_floor h0]
  have hk : ⌊w⌋₊ ≤ n := by exact_mod_cast f0.trans hn
  have low : ∀ k : ℕ, (k : ℝ) ≤ w →
      ∑ i ∈ range (k + 1), |(i : ℝ) - w| = (k + 1) * w - k * (k + 1) / 2 := fun k => by
    induction k with
    | zero => intro _; simp [abs_of_nonneg h0]
    | succ k ih =>
      intro hk
      push_cast at hk
      rw [sum_range_succ, ih (by linarith)]
      push_cast
      rw [abs_of_nonpos (by linarith)]; ring
  have key : ∀ d : ℕ, ∑ i ∈ range (⌊w⌋₊ + d + 1), |(i : ℝ) - w| =
      w ^ 2 + bump w + (⌊w⌋₊ + d : ℕ) * ((⌊w⌋₊ + d : ℕ) + 1) / 2 - (⌊w⌋₊ + d : ℕ) * w := fun d => by
    induction d with
    | zero =>
      rw [add_zero, low _ f0, bump, e]; ring
    | succ d ih =>
      rw [← add_assoc, sum_range_succ, ih]
      push_cast
      rw [abs_of_nonneg (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)]; ring
  have := key (n - ⌊w⌋₊)
  rwa [Nat.add_sub_cancel' hk] at this

/-- A trapezoid as a sum of absolute values. -/
theorem hat {c s z : ℝ} (hs : 0 < s) (hc : 0 < c) :
    2 * max (min (min s c) (min ((c + s) / 2 - z) ((c + s) / 2 + z))) 0 =
      |z + (c + s) / 2| - |z + (c - s) / 2| - |z - (c - s) / 2| + |z - (c + s) / 2| := by
  have flat : ∀ q : ℝ, |z + q| + |z - q| = 2 * max |z| |q| := fun q => by
    rcases abs_cases z with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases abs_cases q with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
    rcases abs_cases (z + q) with ⟨e3, h3⟩ | ⟨e3, h3⟩ <;>
    rcases abs_cases (z - q) with ⟨e4, h4⟩ | ⟨e4, h4⟩ <;>
    rcases max_cases |z| |q| with ⟨e5, h5⟩ | ⟨e5, h5⟩ <;> linarith
  have h1 := flat ((c + s) / 2)
  have h2 := flat ((c - s) / 2)
  have h3 : min ((c + s) / 2 - z) ((c + s) / 2 + z) = (c + s) / 2 - |z| := by
    rcases abs_cases z with ⟨e, h⟩ | ⟨e, h⟩
    · rw [e, min_eq_left (by linarith)]
    · rw [e, min_eq_right (by linarith)]; ring
  have h4 : min s c = (c + s) / 2 - |(c - s) / 2| := by
    rcases abs_cases ((c - s) / 2) with ⟨e, h⟩ | ⟨e, h⟩
    · rw [e, min_eq_left (by linarith)]; ring
    · rw [e, min_eq_right (by linarith)]; ring
  have h5 : |(c + s) / 2| = (c + s) / 2 := abs_of_pos (by linarith)
  have h6 : |(c - s) / 2| ≤ (c + s) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [h5] at h1
  rw [h3, h4]
  rcases max_cases |z| ((c + s) / 2) with ⟨e1, k1⟩ | ⟨e1, k1⟩ <;>
  rcases max_cases |z| |(c - s) / 2| with ⟨e2, k2⟩ | ⟨e2, k2⟩ <;>
  rcases min_cases ((c + s) / 2 - |(c - s) / 2|) ((c + s) / 2 - |z|) with ⟨e3, k3⟩ | ⟨e3, k3⟩ <;>
  rcases max_cases (min ((c + s) / 2 - |(c - s) / 2|) ((c + s) / 2 - |z|)) 0
    with ⟨e4, k4⟩ | ⟨e4, k4⟩ <;> linarith

/-- **The chord of a tilted square**, as a sum over the heights of its four corners. -/
theorem chord_formula {θ : ℝ} (hs : 0 < Real.sin θ) (hc : 0 < Real.cos θ) (p : ℝ × ℝ) (v : ℝ) :
    chord p θ v = (|v - (p.2 - (Real.cos θ + Real.sin θ) / 2)| - |v - (p.2 - (Real.cos θ - Real.sin θ) / 2)|
      - |v - (p.2 + (Real.cos θ - Real.sin θ) / 2)| + |v - (p.2 + (Real.cos θ + Real.sin θ) / 2)|) /
        (2 * (Real.sin θ * Real.cos θ)) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  rw [chord_eq (fun h => (mul_pos hs hc).ne' h)]
  have set_eq : {x | (x, v) ∈ unitSquare p θ} = Set.Icc
      (max (p.1 - (1 / 2 + (v - p.2) * Real.sin θ) / Real.cos θ)
        (p.1 + ((v - p.2) * Real.cos θ - 1 / 2) / Real.sin θ))
      (min (p.1 + (1 / 2 - (v - p.2) * Real.sin θ) / Real.cos θ)
        (p.1 + (1 / 2 + (v - p.2) * Real.cos θ) / Real.sin θ)) := by
    ext x
    rw [Set.mem_Icc, max_le_iff, le_min_iff]
    show (|_| ≤ _ ∧ |_| ≤ _) ↔ _
    simp only [ucoord, vcoord]
    have e1 : p.1 - (1 / 2 + (v - p.2) * Real.sin θ) / Real.cos θ ≤ x ↔
        -(1 / 2 + (v - p.2) * Real.sin θ) ≤ (x - p.1) * Real.cos θ := by
      rw [sub_le_comm, le_div_iff₀ hc]; constructor <;> intro h <;> linarith
    have e2 : p.1 + ((v - p.2) * Real.cos θ - 1 / 2) / Real.sin θ ≤ x ↔
        (v - p.2) * Real.cos θ - 1 / 2 ≤ (x - p.1) * Real.sin θ := by
      rw [← le_sub_iff_add_le', div_le_iff₀ hs]
    have e3 : x ≤ p.1 + (1 / 2 - (v - p.2) * Real.sin θ) / Real.cos θ ↔
        (x - p.1) * Real.cos θ ≤ 1 / 2 - (v - p.2) * Real.sin θ := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hc]
    have e4 : x ≤ p.1 + (1 / 2 + (v - p.2) * Real.cos θ) / Real.sin θ ↔
        (x - p.1) * Real.sin θ ≤ 1 / 2 + (v - p.2) * Real.cos θ := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hs]
    rw [abs_le, abs_le, e1, e2, e3, e4]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [set_eq, Real.volume_real_Icc]
  set s := Real.sin θ
  set c := Real.cos θ
  have hq := mul_pos hs hc
  rw [eq_div_iff (by positivity), ← mul_assoc, mul_right_comm, mul_comm _ (2 : ℝ),
    show v - (p.2 - (c + s) / 2) = (v - p.2) + (c + s) / 2 by ring,
    show v - (p.2 - (c - s) / 2) = (v - p.2) + (c - s) / 2 by ring,
    show v - (p.2 + (c - s) / 2) = (v - p.2) - (c - s) / 2 by ring,
    show v - (p.2 + (c + s) / 2) = (v - p.2) - (c + s) / 2 by ring, ← hat hs hc]
  congr 1
  rw [max_mul_of_nonneg _ _ hq.le, zero_mul]
  congr 1
  have split : ∀ a1 a2 b1 b2 : ℝ, min b1 b2 - max a1 a2 =
      min (min (b1 - a1) (b2 - a2)) (min (b1 - a2) (b2 - a1)) := fun a1 a2 b1 b2 => by
    rcases min_cases b1 b2 with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases max_cases a1 a2 with ⟨e', h'⟩ | ⟨e', h'⟩ <;>
      rw [e, e'] <;> symm <;> apply le_antisymm <;>
      first
      | exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
      | exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
      | exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
      | exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
      | exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  rw [split, min_mul_of_nonneg _ _ hq.le, min_mul_of_nonneg _ _ hq.le, min_mul_of_nonneg _ _ hq.le]
  congr 2
  · field_simp; ring
  · field_simp; ring
  · field_simp; linear_combination 2 * (p.2 - v) * hcs
  · field_simp; linear_combination 2 * (v - p.2) * hcs

/-- **A block saves only at its corners.** The square in place `(a, b)` of an `M` by `N` block has its
centre `a sin θ + b cos θ` above the first one. The heights of the corners are measured from line 0,
which is one step below the first middle line. -/
theorem block_saving {m M N : ℕ} {L θ y : ℝ} (hM : 0 < M) (hN : 0 < N) (hs : 0 < Real.sin θ)
    (hc : 0 < Real.cos θ) (hL : L < m + 1) {p : ℕ → ℕ → ℝ × ℝ}
    (hp : ∀ a < M, ∀ b < N, (p a b).2 = y + a * Real.sin θ + b * Real.cos θ)
    (hin : ∀ a < M, ∀ b < N, unitSquare (p a b) θ ⊆ board L) {w : ℝ}
    (hw : w = y - (Real.cos θ + Real.sin θ) / 2 + (m + 1 - L) / 2) :
    ∑ a ∈ range M, ∑ b ∈ range N, saving m L (p a b) θ =
      (bump (w + M * Real.sin θ) + bump (w + N * Real.cos θ) - bump w -
        bump (w + M * Real.sin θ + N * Real.cos θ)) / (2 * (Real.sin θ * Real.cos θ)) := by
  have hq := mul_pos hs hc
  -- the sum of distances of one corner from the lines 0, ..., m + 1
  let A : ℝ → ℝ := fun u => ∑ i ∈ range (m + 1 + 1), |(i : ℝ) - u|
  let g : ℕ → ℕ → ℝ := fun a b => A (w + a * Real.sin θ + b * Real.cos θ)
  have one : ∀ a < M, ∀ b < N, saving m L (p a b) θ = 1 - (g a b - g (a + 1) b - g a (b + 1) +
      g (a + 1) (b + 1)) / (2 * (Real.sin θ * Real.cos θ)) := fun a ha b hb => by
    obtain ⟨-, -, w1, w2⟩ := wall (hin a ha b hb)
    rw [abs_of_pos hs] at w1 w2
    have hy := hp a ha b hb
    let F : ℕ → ℝ := fun i => chord (p a b) θ (i - (m + 1 - L) / 2)
    have hF : ∀ i, F i = (|(i : ℝ) - (w + a * Real.sin θ + b * Real.cos θ)|
        - |(i : ℝ) - (w + (a + 1 : ℕ) * Real.sin θ + b * Real.cos θ)|
        - |(i : ℝ) - (w + a * Real.sin θ + (b + 1 : ℕ) * Real.cos θ)|
        + |(i : ℝ) - (w + (a + 1 : ℕ) * Real.sin θ + (b + 1 : ℕ) * Real.cos θ)|) /
          (2 * (Real.sin θ * Real.cos θ)) := fun i => by
      simp only [F]
      rw [chord_formula hs hc, hy, hw]
      push_cast
      congr 1
      congr 1
      · congr 1
        · congr 1 <;> congr 1 <;> ring
        · congr 1; ring
      · congr 1; ring
    have out : ∀ v, (v < 0 ∨ L ≤ v) → chord (p a b) θ v = 0 := fun v hv => by
      have : justAbove (openSquare (p a b) θ) v = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => by
          rcases hv with hv | hv
          · obtain ⟨e, h1, h2⟩ := ((mem_above.1 hx).and (Ioo_mem_nhdsGT (neg_pos.2 hv))).exists
            have := (hin a ha b hb (open_sub _ _ h1)).2.2.1
            dsimp only at this
            linarith [h2.2]
          · obtain ⟨e, h1, h2⟩ := ((mem_above.1 hx).and self_mem_nhdsWithin).exists
            have := (hin a ha b hb (open_sub _ _ h1)).2.2.2
            have h3 : 0 < e := h2
            dsimp only at this
            linarith
      rw [chord, this]; simp
    have s1 : ∑ i ∈ range (m + 1 + 1), F i = ∑ j ∈ range m, chord (p a b) θ (midline m L j) := by
      rw [sum_range_succ, sum_range_succ']
      have z0 : F 0 = 0 := out _ (.inl (by push_cast; linarith))
      have z1 : F (m + 1) = 0 := out _ (.inr (by push_cast; linarith))
      rw [z0, z1, add_zero, add_zero]
      refine sum_congr rfl fun j _ => ?_
      simp only [F, midline]; push_cast; rfl
    rw [saving, ← s1, sum_congr rfl fun i _ => hF i, ← sum_div, sum_add_distrib, sum_sub_distrib,
      sum_sub_distrib]
  have tele : ∑ a ∈ range M, ∑ b ∈ range N, (g a b - g (a + 1) b - g a (b + 1) + g (a + 1) (b + 1)) =
      g 0 0 - g M 0 - g 0 N + g M N := by
    have h1 : ∀ a, ∑ b ∈ range N, (g a b - g (a + 1) b - g a (b + 1) + g (a + 1) (b + 1)) =
        (g a 0 - g a N) - (g (a + 1) 0 - g (a + 1) N) := fun a => by
      rw [← sum_range_sub' (g a) N, ← sum_range_sub' (g (a + 1)) N, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [sum_congr rfl fun a _ => h1 a, sum_range_sub' (fun a => g a 0 - g a N) M]
    ring
  have total : ∑ a ∈ range M, ∑ b ∈ range N, saving m L (p a b) θ =
      M * N - (g 0 0 - g M 0 - g 0 N + g M N) / (2 * (Real.sin θ * Real.cos θ)) := by
    rw [← tele, sum_div]
    rw [sum_congr rfl fun a ha => (sum_congr rfl fun b hb =>
      one a (mem_range.1 ha) b (mem_range.1 hb)).trans (by rw [sum_sub_distrib, ← sum_div])]
    rw [sum_sub_distrib]
    simp
  -- all four corners lie between line 0 and line m + 1
  have lo : 0 ≤ w := by
    obtain ⟨-, -, w1, -⟩ := wall (hin 0 hM 0 hN)
    rw [abs_of_pos hs, hp 0 hM 0 hN] at w1
    push_cast at w1
    linarith
  have hi : w + M * Real.sin θ + N * Real.cos θ ≤ m + 1 := by
    obtain ⟨-, -, -, w2⟩ := wall (hin (M - 1) (by omega) (N - 1) (by omega))
    rw [abs_of_pos hs, hp _ (by omega) _ (by omega), Nat.cast_pred hM, Nat.cast_pred hN] at w2
    linarith
  have hMs : 0 ≤ M * Real.sin θ := mul_nonneg (Nat.cast_nonneg _) hs.le
  have hNc : 0 ≤ N * Real.cos θ := mul_nonneg (Nat.cast_nonneg _) hc.le
  have hA : ∀ u : ℝ, 0 ≤ u → u ≤ m + 1 →
      A u = u ^ 2 + bump u + (m + 1 : ℕ) * ((m + 1 : ℕ) + 1) / 2 - (m + 1 : ℕ) * u := fun u h1 h2 =>
    sum_abs h1 (by push_cast; exact h2)
  rw [total]
  simp only [g, Nat.cast_zero, zero_mul, add_zero]
  rw [hA _ lo (by linarith), hA _ (by linarith) (by linarith), hA _ (by linarith) (by linarith),
    hA _ (by linarith) hi, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  ring

/-- A block of tilted squares saves at most `1 / (4 sin θ cos θ)`, whatever its size. -/
theorem block_saving_le {m M N : ℕ} {L θ y : ℝ} (hM : 0 < M) (hN : 0 < N) (hs : 0 < Real.sin θ)
    (hc : 0 < Real.cos θ) (hL : L < m + 1) {p : ℕ → ℕ → ℝ × ℝ}
    (hp : ∀ a < M, ∀ b < N, (p a b).2 = y + a * Real.sin θ + b * Real.cos θ)
    (hin : ∀ a < M, ∀ b < N, unitSquare (p a b) θ ⊆ board L) :
    ∑ a ∈ range M, ∑ b ∈ range N, saving m L (p a b) θ ≤ 1 / (4 * (Real.sin θ * Real.cos θ)) := by
  have hq := mul_pos hs hc
  rw [block_saving hM hN hs hc hL hp hin rfl, div_le_div_iff₀ (by positivity) (by positivity)]
  set w := y - (Real.cos θ + Real.sin θ) / 2 + (m + 1 - L) / 2
  have h1 := bump_le (w + M * Real.sin θ)
  have h2 := bump_le (w + N * Real.cos θ)
  have h3 := bump_nonneg w
  have h4 := bump_nonneg (w + M * Real.sin θ + N * Real.cos θ)
  nlinarith

end Theory
