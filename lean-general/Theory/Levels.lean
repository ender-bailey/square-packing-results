import Theory.Rows

/-!
# Rounding heights to rows

`levels`: `(m + 1) m - 1` heights below `m`, at most `m` of them in any window of width `w`, where `1 - w` is
small. Then they can be moved to whole heights, or to heights in between where a square is really in between, so
that the order stays the same and differences of at most 1 change little. `tilt_bound` uses it.
-/

namespace Theory

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Whole heights for offsets near 0 and 1, the offset itself in between. -/
noncomputable def lift (τ g : ℝ) : ℝ := if g < τ then 0 else if g < 1 - τ then g else 1

theorem lift_cases (τ g : ℝ) : g < τ ∧ lift τ g = 0 ∨ (τ ≤ g ∧ g < 1 - τ) ∧ lift τ g = g ∨
    (τ ≤ g ∧ 1 - τ ≤ g) ∧ lift τ g = 1 := by
  unfold lift
  split_ifs with h1 h2
  · exact .inl ⟨h1, rfl⟩
  · exact .inr (.inl ⟨⟨not_lt.1 h1, h2⟩, rfl⟩)
  · exact .inr (.inr ⟨⟨not_lt.1 h1, not_lt.1 h2⟩, rfl⟩)

/-- A height that is clearly above the start of a level lies at least `q` windows above every height that is `q`
or more levels lower. -/
theorem climb_ge {m : ℕ} {w η : ℝ} (hw : 0 < w) (η0 : 0 ≤ η) (hη : m * (1 - w) ≤ η)
    (hcard : Fintype.card ι + 1 = (m + 1) * m) (y : ι → ℝ) (y0 : ∀ i, 0 ≤ y i) (ym : ∀ i, y i < m)
    (hd : ∀ T : Finset ι, (∀ i ∈ T, ∀ j ∈ T, y i - y j < w) → T.card ≤ m) {i j : ι} {a q : ℕ}
    (hi : y i < (a + 1 : ℕ) * w) (hj : ((a + 1 + q : ℕ) : ℝ) * w + η ≤ y j) : y i + (q + 1 : ℕ) * w ≤ y j := by
  by_contra hc
  rw [not_le] at hc
  have hr : a + 1 + q < m := by
    by_contra h
    have : (m : ℝ) ≤ (a + 1 + q : ℕ) := by exact_mod_cast not_lt.1 h
    nlinarith [ym j, mul_le_mul_of_nonneg_right this hw.le]
  obtain ⟨b, hb⟩ : ∃ b, m = a + 1 + q + b := ⟨m - (a + 1 + q), by omega⟩
  have hbr : (m : ℝ) = (a + 1 + q : ℕ) + b := by exact_mod_cast hb
  have q0 : 0 ≤ (q : ℝ) * w := by positivity
  have aq : ((a + 1 + q : ℕ) : ℝ) * w = (a + 1 : ℕ) * w + q * w := by push_cast; ring
  have q1 : ((q + 1 : ℕ) : ℝ) * w = q * w + w := by push_cast; ring
  have A := windows hw y hd 0 (a + 1) (univ.filter fun x => y x < (a + 1 : ℕ) * w) fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx
    exact ⟨y0 x, by linarith⟩
  have B := windows hw y hd (y i) (q + 1)
    (insert i (insert j (univ.filter fun x => (a + 1 : ℕ) * w ≤ y x ∧ y x < y j))) fun x hx => by
    simp only [mem_insert, mem_filter, mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨h1, h2⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, hc⟩
    · exact ⟨by linarith, by linarith⟩
  have D := windows hw y hd (y j) b (univ.filter fun x => y j ≤ y x) fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx
    refine ⟨hx, ?_⟩
    have e : ((a + 1 + q : ℕ) : ℝ) * w + b * w = m * w := by rw [hbr]; ring
    linarith [ym x]
  rw [card_insert_of_notMem, card_insert_of_notMem] at B
  · have cover : (univ : Finset ι) = (univ.filter fun x => y x < (a + 1 : ℕ) * w) ∪
        ((univ.filter fun x => (a + 1 : ℕ) * w ≤ y x ∧ y x < y j) ∪ univ.filter fun x => y j ≤ y x) := by
      ext x
      simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
      rcases lt_or_ge (y x) ((a + 1 : ℕ) * w) with h | h
      · exact .inl h
      · rcases lt_or_ge (y x) (y j) with h' | h'
        · exact .inr (.inl ⟨h, h'⟩)
        · exact .inr (.inr h')
    have c1 := card_union_le (univ.filter fun x => y x < (a + 1 : ℕ) * w)
      ((univ.filter fun x => (a + 1 : ℕ) * w ≤ y x ∧ y x < y j) ∪ univ.filter fun x => y j ≤ y x)
    have c2 := card_union_le (univ.filter fun x => (a + 1 : ℕ) * w ≤ y x ∧ y x < y j)
      (univ.filter fun x => y j ≤ y x)
    rw [← cover, card_univ] at c1
    have total : m * (a + 1) + m * (q + 1) + m * b = (m + 1) * m := by
      have : m * (a + 1) + m * (q + 1) + m * b = m * (a + 1 + q + b) + m := by ring
      rw [this, ← hb]; ring
    omega
  · simp
  · simp only [mem_insert, mem_filter, mem_univ, true_and, not_or, not_and, not_lt]
    exact ⟨fun h => by rw [h] at hi; linarith, fun h => by linarith⟩

/-- **Rounding.** `u` is a list of centres in one direction, `v` the places in an exact arrangement. Places less
than 1 apart come from centres less than `1 - δ` apart, places at most 1 apart from centres at most `1 + h` apart,
and the order is the same. -/
structure Near (u v : ι → ℝ) (δ h : ℝ) : Prop where
  close : ∀ i j, |v i - v j| < 1 → |u i - u j| < 1 - δ
  far : ∀ i j, |v i - v j| ≤ 1 → |u i - u j| ≤ 1 + h
  mono : ∀ i j, v i < v j → u i < u j

omit [Fintype ι] [DecidableEq ι] in
theorem Near.flip {u v : ι → ℝ} {δ h : ℝ} (N : Near u v δ h) (a b : ℝ) :
    Near (fun i => a - u i) (fun i => b - v i) δ h := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j H => ?_⟩
  · rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left]; exact N.close j i
  · rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left]; exact N.far j i
  · have := N.mono j i (by linarith)
    linarith

theorem levels {m : ℕ} {w η δ : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (η0 : 0 ≤ η) (hη : m * (1 - w) ≤ η) (δ0 : 0 ≤ δ)
    (hs : 2 * (η + δ) < 1) (hηw : η + (1 - w) ≤ 1) (hcard : Fintype.card ι + 1 = (m + 1) * m) (y : ι → ℝ)
    (y0 : ∀ i, 0 ≤ y i) (ym : ∀ i, y i < m)
    (hd : ∀ T : Finset ι, (∀ i ∈ T, ∀ j ∈ T, y i - y j < w) → T.card ≤ m) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ m) ∧ Near y v δ (2 * η + δ) := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = η + δ := ⟨_, rfl⟩
  let R : ι → ℕ := fun i => ⌊y i / w⌋₊
  let g : ι → ℝ := fun i => y i - R i * w
  have g0 : ∀ i, 0 ≤ g i := fun i => by
    have := Nat.floor_le (div_nonneg (y0 i) hw.le)
    rw [le_div_iff₀ hw] at this
    exact sub_nonneg.2 this
  have g1 : ∀ i, g i < w := fun i => by
    have := Nat.lt_floor_add_one (y i / w)
    rw [div_lt_iff₀ hw] at this
    change y i - R i * w < w
    linarith
  have yg : ∀ i, y i = R i * w + g i := fun i => by simp only [g]; ring
  have up : ∀ i j q, R j = R i + (q + 1) → η ≤ g j → g i ≤ g j := fun i j q h hg => by
    have := climb_ge hw η0 hη hcard y y0 ym hd (i := i) (j := j) (a := R i) (q := q)
      (by rw [yg i]; push_cast; linarith [g1 i]) (by rw [yg j, h]; push_cast; linarith)
    rw [yg i, yg j, h] at this
    push_cast at this
    linarith
  have mono : ∀ i j, y i ≤ y j → R i ≤ R j := fun i j h => Nat.floor_le_floor (div_le_div_of_nonneg_right h hw.le)
  let v : ι → ℝ := fun i => R i + lift τ (g i)
  -- everything for a pair in order
  have main : ∀ i j, y i ≤ y j → v i ≤ v j ∧ (v j - v i < 1 → y j - y i < 1 - δ) ∧
      (v j - v i ≤ 1 → y j - y i ≤ 1 + (2 * η + δ)) := fun i j h => by
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (mono i j h)
    have hq' : (R j : ℝ) = R i + q := by exact_mod_cast hq
    have h' := h
    rw [yg i, yg j, hq'] at h'
    simp only [v]
    rw [yg i, yg j, hq']
    have a0 := g0 i; have a1 := g1 i; have b0 := g0 j; have b1 := g1 j
    match q, hq with
    | 0, _ =>
      push_cast at h' ⊢
      rcases lift_cases τ (g i) with ⟨c1, c⟩ | ⟨⟨c1, c2⟩, c⟩ | ⟨⟨c1, c2⟩, c⟩ <;>
        rcases lift_cases τ (g j) with ⟨d1, d⟩ | ⟨⟨d1, d2⟩, d⟩ | ⟨⟨d1, d2⟩, d⟩ <;> rw [c, d] <;>
        refine ⟨?_, fun _ => ?_, fun _ => ?_⟩ <;> linarith
    | 1, hq =>
      have up1 := up i j 0 hq
      push_cast at h' ⊢
      rcases lt_or_ge (g j) η with e | e
      · have d : lift τ (g j) = 0 := ite_eq_left (by linarith)
        rcases lift_cases τ (g i) with ⟨c1, c⟩ | ⟨⟨c1, c2⟩, c⟩ | ⟨⟨c1, c2⟩, c⟩ <;> rw [c, d] <;>
          refine ⟨?_, fun _ => ?_, fun _ => ?_⟩ <;> linarith
      · have e1 := up1 e
        rcases lift_cases τ (g i) with ⟨c1, c⟩ | ⟨⟨c1, c2⟩, c⟩ | ⟨⟨c1, c2⟩, c⟩ <;>
          rcases lift_cases τ (g j) with ⟨d1, d⟩ | ⟨⟨d1, d2⟩, d⟩ | ⟨⟨d1, d2⟩, d⟩ <;> rw [c, d] <;>
          refine ⟨?_, fun _ => ?_, fun _ => ?_⟩ <;> linarith
    | 2, hq =>
      have up1 := up i j 1 hq
      push_cast at h' ⊢
      rcases lt_or_ge (g j) η with e | e
      · have d : lift τ (g j) = 0 := ite_eq_left (by linarith)
        rcases lift_cases τ (g i) with ⟨c1, c⟩ | ⟨⟨c1, c2⟩, c⟩ | ⟨⟨c1, c2⟩, c⟩ <;> rw [c, d] <;>
          refine ⟨?_, fun _ => ?_, fun _ => ?_⟩ <;> linarith
      · have e1 := up1 e
        rcases lift_cases τ (g i) with ⟨c1, c⟩ | ⟨⟨c1, c2⟩, c⟩ | ⟨⟨c1, c2⟩, c⟩ <;>
          rcases lift_cases τ (g j) with ⟨d1, d⟩ | ⟨⟨d1, d2⟩, d⟩ | ⟨⟨d1, d2⟩, d⟩ <;> rw [c, d] <;>
          refine ⟨?_, fun _ => ?_, fun _ => ?_⟩ <;> linarith
    | q + 3, _ =>
      have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have c : lift τ (g i) ≤ 1 := by
        rcases lift_cases τ (g i) with ⟨c1, c⟩ | ⟨⟨c1, c2⟩, c⟩ | ⟨⟨c1, c2⟩, c⟩ <;> rw [c] <;> linarith
      have d : 0 ≤ lift τ (g j) := by
        rcases lift_cases τ (g j) with ⟨d1, d⟩ | ⟨⟨d1, d2⟩, d⟩ | ⟨⟨d1, d2⟩, d⟩ <;> rw [d] <;> linarith
      push_cast
      refine ⟨?_, fun _ => ?_, fun _ => ?_⟩ <;> linarith
  refine ⟨v, fun i => ?_, fun i j H => ?_, fun i j H => ?_, fun i j H => ?_⟩
  · have r0 : (0 : ℝ) ≤ R i := Nat.cast_nonneg _
    have a0 := g0 i
    have a1 := g1 i
    have yi := ym i
    rw [yg i] at yi
    change 0 ≤ R i + lift τ (g i) ∧ R i + lift τ (g i) ≤ m
    rcases lt_trichotomy (R i) m with h | h | h
    · have h : (R i : ℝ) + 1 ≤ m := by exact_mod_cast h
      rcases lift_cases τ (g i) with ⟨c1, c⟩ | ⟨⟨c1, c2⟩, c⟩ | ⟨⟨c1, c2⟩, c⟩ <;> rw [c] <;>
        constructor <;> linarith
    · rw [h] at yi ⊢
      have : lift τ (g i) = 0 := ite_eq_left (by linarith)
      rw [this]
      constructor <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · have h : (m : ℝ) + 1 ≤ R i := by exact_mod_cast h
      nlinarith
  · obtain ⟨H1, H2⟩ := abs_lt.1 H
    rcases le_total (y i) (y j) with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact (main i j h).2.1 (by linarith)
    · rw [abs_of_nonneg (by linarith)]; exact (main j i h).2.1 (by linarith)
  · obtain ⟨H1, H2⟩ := abs_le.1 H
    rcases le_total (y i) (y j) with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact (main i j h).2.2 (by linarith)
    · rw [abs_of_nonneg (by linarith)]; exact (main j i h).2.2 (by linarith)
  · by_contra h
    linarith [(main j i (not_lt.1 h)).1]

end Theory
