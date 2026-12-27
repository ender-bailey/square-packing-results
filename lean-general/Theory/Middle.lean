import Theory.Budget
import Mathlib.MeasureTheory.Measure.Real

/-!
# The middle lines and the exact budget

The container has side `L` with `m < L < m + 1`, so `m` is `k - 1`. The `m` middle lines have mutual
distance 1 and lie symmetrically around the middle. Everything is measured just above a line, so an
upright square belongs to the line that meets its inside or its lower edge.
-/

namespace Theory

open Sq26 Finset MeasureTheory Filter Topology

noncomputable section

/-- What a set shows on the horizontal lines just above height `v`. -/
def justAbove (S : Set (ℝ × ℝ)) (v : ℝ) : Set ℝ := {x | ∀ᶠ e in 𝓝[>] (0 : ℝ), (x, v + e) ∈ S}

/-- The length of the chord of a square just above height `v`. -/
def chord (p : ℝ × ℝ) (θ v : ℝ) : ℝ := volume.real (justAbove (openSquare p θ) v)

/-- The empty length just above height `v`. -/
def emptyLen {n : ℕ} (L : ℝ) (p : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (v : ℝ) : ℝ :=
  volume.real (Set.Icc 0 L \ ⋃ i, justAbove (openSquare (p i) (θ i)) v)

/-- Middle line number `j`, for `j = 0, ..., m - 1`. -/
def midline (m : ℕ) (L : ℝ) (j : ℕ) : ℝ := j + 1 - (m + 1 - L) / 2

/-- An upright square has one of the four angles that are multiples of 90 degrees. -/
def Upright (θ : ℝ) : Prop := Real.sin θ * Real.cos θ = 0

theorem mem_above {S : Set (ℝ × ℝ)} {v x : ℝ} :
    x ∈ justAbove S v ↔ ∀ᶠ e in 𝓝[>] (0 : ℝ), (x, v + e) ∈ S := Iff.rfl

theorem above_disjoint {S T : Set (ℝ × ℝ)} (h : Disjoint S T) (v : ℝ) :
    Disjoint (justAbove S v) (justAbove T v) := by
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  obtain ⟨e, h3, h4⟩ := ((mem_above.1 h1).and (mem_above.1 h2)).exists
  exact Set.disjoint_left.1 h h3 h4

theorem abs_between {a b t B : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : |a| < B) (hb : |b| < B) :
    |(1 - t) * a + t * b| < B := by
  rw [abs_lt] at *
  constructor
  · nlinarith [mul_nonneg ht (by linarith [hb.1] : 0 ≤ b + B),
      mul_nonneg (sub_nonneg.2 ht') (by linarith [ha.1] : 0 ≤ a + B)]
  · nlinarith [mul_nonneg ht (by linarith [hb.2] : 0 ≤ B - b),
      mul_nonneg (sub_nonneg.2 ht') (by linarith [ha.2] : 0 ≤ B - a)]

theorem above_measurable (p : ℝ × ℝ) (θ v : ℝ) : MeasurableSet (justAbove (openSquare p θ) v) := by
  refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
  rcases eq_or_lt_of_le (hz.1.trans hz.2) with h | h
  · have : z = x := le_antisymm (h ▸ hz.2) hz.1
    rw [this]; exact hx
  rw [mem_above] at *
  filter_upwards [hx, hy] with e h1 h2
  have hd : 0 < y - x := sub_pos.2 h
  have t0 : 0 ≤ (z - x) / (y - x) := div_nonneg (sub_nonneg.2 hz.1) hd.le
  have t1 : (z - x) / (y - x) ≤ 1 := (div_le_one hd).2 (by linarith [hz.2])
  have e0 : z = (1 - (z - x) / (y - x)) * x + (z - x) / (y - x) * y := by field_simp; ring
  constructor
  · have : ucoord p θ (z, v + e) = (1 - (z - x) / (y - x)) * ucoord p θ (x, v + e) +
        (z - x) / (y - x) * ucoord p θ (y, v + e) := by
      simp only [ucoord]; linear_combination Real.cos θ * e0
    rw [this]; exact abs_between t0 t1 h1.1 h2.1
  · have : vcoord p θ (z, v + e) = (1 - (z - x) / (y - x)) * vcoord p θ (x, v + e) +
        (z - x) / (y - x) * vcoord p θ (y, v + e) := by
      simp only [vcoord]; linear_combination -Real.sin θ * e0
    rw [this]; exact abs_between t0 t1 h1.2 h2.2

theorem open_sub (p : ℝ × ℝ) (θ : ℝ) : openSquare p θ ⊆ unitSquare p θ := fun _ h => ⟨h.1.le, h.2.le⟩

theorem above_sub {L θ v : ℝ} {p : ℝ × ℝ} (h : unitSquare p θ ⊆ board L) :
    justAbove (openSquare p θ) v ⊆ Set.Icc 0 L := fun x hx => by
  obtain ⟨e, he⟩ := (mem_above.1 hx).exists
  have := h (open_sub _ _ he)
  exact ⟨this.1, this.2.1⟩

/-- On every line the chords and the empty length add up to the side. -/
theorem emptyLen_eq {n : ℕ} {L : ℝ} (hL : 0 ≤ L) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) (v : ℝ) : emptyLen L p θ v = L - ∑ i, chord (p i) (θ i) v := by
  have hs : (⋃ i, justAbove (openSquare (p i) (θ i)) v) ⊆ Set.Icc 0 L :=
    Set.iUnion_subset fun i => above_sub (P.inside i)
  have hf : ∀ i, volume (justAbove (openSquare (p i) (θ i)) v) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top (by simp) (measure_mono (above_sub (L := L) (P.inside i)))
  have hu : volume.real (⋃ i, justAbove (openSquare (p i) (θ i)) v) = ∑ i, chord (p i) (θ i) v :=
    measureReal_iUnion_fintype (fun i j hij => above_disjoint (P.disjoint i j hij) v)
      (fun i => above_measurable _ _ _) hf
  rw [emptyLen, measureReal_sdiff hs (MeasurableSet.iUnion fun i => above_measurable _ _ _) (by simp),
    hu,
    Real.volume_real_Icc_of_le hL, sub_zero]

theorem emptyLen_nonneg {n : ℕ} (L : ℝ) (p : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (v : ℝ) :
    0 ≤ emptyLen L p θ v := measureReal_nonneg

theorem chord_nonneg (p : ℝ × ℝ) (θ v : ℝ) : 0 ≤ chord p θ v := measureReal_nonneg

theorem Upright.square {θ : ℝ} (h : Upright θ) (p : ℝ × ℝ) :
    openSquare p θ = {z | |z.1 - p.1| < 1 / 2 ∧ |z.2 - p.2| < 1 / 2} := by
  have h1 := Real.sin_sq_add_cos_sq θ
  rcases mul_eq_zero.1 h with h0 | h0
  · have : Real.cos θ = 1 ∨ Real.cos θ = -1 := sq_eq_one_iff.1 (by nlinarith)
    ext z
    show (|_| < _ ∧ |_| < _) ↔ (|_| < _ ∧ |_| < _)
    simp only [ucoord, vcoord, h0]
    rcases this with e | e <;> rw [e] <;> simp [← abs_neg (z.1 - p.1), ← abs_neg (z.2 - p.2)]
  · have : Real.sin θ = 1 ∨ Real.sin θ = -1 := sq_eq_one_iff.1 (by nlinarith)
    ext z
    show (|_| < _ ∧ |_| < _) ↔ (|_| < _ ∧ |_| < _)
    simp only [ucoord, vcoord, h0]
    rcases this with e | e <;> rw [e] <;>
      simp [← abs_neg (z.1 - p.1), ← abs_neg (z.2 - p.2), and_comm]

/-- An upright square has chord 1 on the lines from its lower edge to below its upper edge. -/
theorem Upright.chord {θ : ℝ} (h : Upright θ) (p : ℝ × ℝ) (v : ℝ) :
    chord p θ v = if p.2 - 1 / 2 ≤ v ∧ v < p.2 + 1 / 2 then 1 else 0 := by
  unfold Theory.chord
  split_ifs with hv
  · have : justAbove (openSquare p θ) v = Set.Ioo (p.1 - 1 / 2) (p.1 + 1 / 2) := by
      rw [h.square]
      ext x
      constructor
      · intro hx
        obtain ⟨e, he⟩ := (mem_above.1 hx).exists
        have := abs_lt.1 he.1
        constructor <;> linarith [this.1, this.2]
      · intro hx
        rw [mem_above]
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hv.2)] with e he
        refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;>
          linarith [hx.1, hx.2, he.1, he.2, hv.1]
    rw [this, Real.volume_real_Ioo_of_le (by linarith)]; ring
  · have : justAbove (openSquare p θ) v = ∅ := by
      rw [h.square]
      refine Set.eq_empty_of_forall_notMem fun x hx => hv ⟨?_, ?_⟩
      · by_contra hlt
        have hlt := not_le.1 hlt
        obtain ⟨e, h1, h2⟩ := ((mem_above.1 hx).and (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
        have := (abs_lt.1 h1.2).1
        dsimp only at this
        linarith [h2.2]
      · obtain ⟨e, h1, h2⟩ := ((mem_above.1 hx).and self_mem_nhdsWithin).exists
        have := (abs_lt.1 h1.2).2
        have h3 : 0 < e := h2
        dsimp only at this
        linarith
    rw [this]; simp

/-- **Every upright square belongs to exactly one middle line.** -/
theorem upright_once {m : ℕ} {L θ : ℝ} (hL : L < m + 1) {p : ℝ × ℝ} (h : Upright θ)
    (hin : unitSquare p θ ⊆ board L) : ∑ j ∈ range m, chord p θ (midline m L j) = 1 := by
  obtain ⟨-, h1, h2⟩ := centre_in hin
  set u := p.2 - 1 / 2 + (m + 1 - L) / 2 with hu
  have u0 : 0 < u := by linarith
  have f1 := Nat.ceil_lt_add_one u0.le
  have f2 := Nat.le_ceil u
  have f3 : 0 < ⌈u⌉₊ := Nat.ceil_pos.2 u0
  have f4 : ⌈u⌉₊ < m + 1 := by
    have : u ≤ (m : ℕ) := by linarith
    exact Nat.lt_succ_of_le (Nat.ceil_le.2 this)
  rw [sum_eq_single (⌈u⌉₊ - 1)]
  · rw [h.chord, ite_eq_left]
    simp only [midline]
    rw [Nat.cast_pred f3]
    constructor <;> linarith
  · intro j _ hj
    rw [h.chord, ite_eq_right]
    simp only [midline]
    rintro ⟨a, b⟩
    refine hj ?_
    have a' : u ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have b' : ((j + 1 : ℕ) : ℝ) < ⌈u⌉₊ + 1 := by push_cast; linarith
    have := Nat.ceil_le.2 a'
    have : j + 1 < ⌈u⌉₊ + 1 := by exact_mod_cast b'
    omega
  · intro hj
    exact absurd (mem_range.2 (by omega)) hj

/-- What square `i` saves on the middle lines. -/
def saving (m : ℕ) (L : ℝ) (p : ℝ × ℝ) (θ : ℝ) : ℝ := 1 - ∑ j ∈ range m, chord p θ (midline m L j)

/-- **The exact budget.** The empty length on the middle lines is what the tilted squares save,
less `m (m + 1 - L)`. -/
theorem exact_budget {m : ℕ} {L : ℝ} (hL0 : 0 ≤ L) (hL : L < m + 1)
    {p : Fin (m * (m + 1)) → ℝ × ℝ} {θ : Fin (m * (m + 1)) → ℝ}
    (P : IsPacking (m * (m + 1)) L p θ) (T : Finset (Fin (m * (m + 1))))
    (hT : ∀ i ∉ T, Upright (θ i)) :
    ∑ j ∈ range m, emptyLen L p θ (midline m L j) =
      ∑ i ∈ T, saving m L (p i) (θ i) - m * (m + 1 - L) := by
  have h1 : ∑ i ∈ T, saving m L (p i) (θ i) = ∑ i, saving m L (p i) (θ i) :=
    sum_subset (subset_univ _) fun i _ hi => by
      rw [saving, upright_once hL (hT i hi) (P.inside i), sub_self]
  rw [h1, sum_congr rfl fun j _ => emptyLen_eq hL0 P _]
  simp only [saving, sum_sub_distrib, sum_const, card_range, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [sum_comm]
  push_cast
  ring

/-- The number of upright squares is at most what fits beside the tilted ones, line by line. -/
theorem upright_le {n m : ℕ} {L : ℝ} (hL0 : 0 ≤ L) (hL : L < m + 1) {p : Fin n → ℝ × ℝ}
    {θ : Fin n → ℝ} (P : IsPacking n L p θ) (T : Finset (Fin n)) (hT : ∀ i ∉ T, Upright (θ i)) :
    ∃ U : ℕ → ℕ, ∑ j ∈ range m, U j = n - T.card ∧
      ∀ j, (U j : ℝ) ≤ L - ∑ i ∈ T, chord (p i) (θ i) (midline m L j) := by
  classical
  let S : ℕ → Finset (Fin n) := fun j =>
    Tᶜ.filter fun i => (p i).2 - 1 / 2 ≤ midline m L j ∧ midline m L j < (p i).2 + 1 / 2
  have hS : ∀ j, ((S j).card : ℝ) = ∑ i ∈ Tᶜ, chord (p i) (θ i) (midline m L j) := fun j => by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(hT i (mem_compl.1 hi)).chord]
    split_ifs <;> simp
  refine ⟨fun j => (S j).card, ?_, fun j => ?_⟩
  · have : (∑ j ∈ range m, ((S j).card : ℝ)) = (Tᶜ.card : ℝ) := by
      rw [sum_congr rfl fun j _ => hS j, sum_comm,
        sum_congr rfl fun i hi => upright_once hL (hT i (mem_compl.1 hi)) (P.inside i)]
      simp
    rw [card_compl, Fintype.card_fin] at this
    exact_mod_cast this
  · have h1 := emptyLen_eq hL0 P (midline m L j)
    have h2 := emptyLen_nonneg L p θ (midline m L j)
    rw [← sum_add_sum_compl T, ← hS] at h1
    dsimp only
    linarith

/-- **Whole units.** The chords of the tilted squares, rounded down on each line, leave room for
`m` more tilted squares. -/
theorem whole_units {m : ℕ} {L : ℝ} (hL0 : 0 ≤ L) (hL : L < m + 1)
    {p : Fin (m * (m + 1)) → ℝ × ℝ} {θ : Fin (m * (m + 1)) → ℝ}
    (P : IsPacking (m * (m + 1)) L p θ) (T : Finset (Fin (m * (m + 1))))
    (hT : ∀ i ∉ T, Upright (θ i)) :
    ∑ j ∈ range m, ⌊∑ i ∈ T, chord (p i) (θ i) (midline m L j)⌋₊ + m ≤ T.card := by
  obtain ⟨U, h1, h2⟩ := upright_le hL0 hL P T hT
  have hc : T.card ≤ m * (m + 1) := by simpa using card_le_univ T
  have h3 : ∀ j ∈ range m, U j + ⌊∑ i ∈ T, chord (p i) (θ i) (midline m L j)⌋₊ ≤ m := fun j _ => by
    have := Nat.floor_le (sum_nonneg fun i (_ : i ∈ T) => chord_nonneg (p i) (θ i) (midline m L j))
    have h4 : ((U j + ⌊∑ i ∈ T, chord (p i) (θ i) (midline m L j)⌋₊ : ℕ) : ℝ) < (m + 1 : ℕ) := by
      push_cast; linarith [h2 j]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
  have h4 := sum_le_sum h3
  rw [sum_add_distrib, h1, sum_const, card_range, smul_eq_mul] at h4
  have : m * (m + 1) = m * m + m := by ring
  omega

/-- **Price of a line.** Each middle line asks for the part missing from the chord to the next whole
number, so 1 if no tilted square meets it. -/
theorem price {m : ℕ} {L : ℝ} (hL0 : 0 ≤ L) (hL : L < m + 1)
    {p : Fin (m * (m + 1)) → ℝ × ℝ} {θ : Fin (m * (m + 1)) → ℝ}
    (P : IsPacking (m * (m + 1)) L p θ) (T : Finset (Fin (m * (m + 1))))
    (hT : ∀ i ∉ T, Upright (θ i)) :
    ∑ j ∈ range m, (1 - Int.fract (∑ i ∈ T, chord (p i) (θ i) (midline m L j))) ≤
      ∑ i ∈ T, saving m L (p i) (θ i) := by
  have h0 := whole_units hL0 hL P T hT
  have h1 : ∀ j ∈ range m, 1 - Int.fract (∑ i ∈ T, chord (p i) (θ i) (midline m L j)) =
      1 + (⌊∑ i ∈ T, chord (p i) (θ i) (midline m L j)⌋₊ : ℝ) -
        ∑ i ∈ T, chord (p i) (θ i) (midline m L j) := fun j _ => by
    rw [natCast_floor_eq_intCast_floor (sum_nonneg fun i _ => chord_nonneg _ _ _), Int.fract]
    ring
  rw [sum_congr rfl h1]
  simp only [saving, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [sum_comm]
  have h2 : (∑ j ∈ range m, (⌊∑ i ∈ T, chord (p i) (θ i) (midline m L j)⌋₊ : ℝ)) + m ≤ T.card := by
    exact_mod_cast h0
  linarith

/-! ## What one square can save -/

theorem isOpen_square (p : ℝ × ℝ) (θ : ℝ) : IsOpen (openSquare p θ) := by
  have h1 : Continuous fun z => |ucoord p θ z| := by unfold ucoord; fun_prop
  have h2 : Continuous fun z => |vcoord p θ z| := by unfold vcoord; fun_prop
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

theorem isClosed_square (p : ℝ × ℝ) (θ : ℝ) : IsClosed (unitSquare p θ) := by
  have h1 : Continuous fun z => |ucoord p θ z| := by unfold ucoord; fun_prop
  have h2 : Continuous fun z => |vcoord p θ z| := by unfold vcoord; fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

theorem line_tendsto (x v : ℝ) : Tendsto (fun e : ℝ => (x, v + e)) (𝓝[>] 0) (𝓝 (x, v)) := by
  have : Tendsto (fun e : ℝ => (x, v + e)) (𝓝 0) (𝓝 (x, v + 0)) := by
    apply Continuous.tendsto; fun_prop
  rw [add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem open_above (p : ℝ × ℝ) (θ v : ℝ) :
    {x | (x, v) ∈ openSquare p θ} ⊆ justAbove (openSquare p θ) v := fun x hx =>
  (line_tendsto x v).eventually ((isOpen_square p θ).mem_nhds hx)

theorem above_closed (p : ℝ × ℝ) (θ v : ℝ) :
    justAbove (openSquare p θ) v ⊆ {x | (x, v) ∈ unitSquare p θ} := fun x hx =>
  (isClosed_square p θ).mem_of_tendsto (line_tendsto x v)
    ((mem_above.1 hx).mono fun _ h => open_sub _ _ h)

/-- For a tilted square `chord` is the length of the plain chord at height `v`. -/
theorem chord_eq {θ : ℝ} (h : ¬ Upright θ) (p : ℝ × ℝ) (v : ℝ) :
    chord p θ v = volume.real {x | (x, v) ∈ unitSquare p θ} := by
  have hs : Real.sin θ ≠ 0 := fun e => h (by rw [Upright, e, zero_mul])
  have hc : Real.cos θ ≠ 0 := fun e => h (by rw [Upright, e, mul_zero])
  have key : {x | (x, v) ∈ unitSquare p θ} \ justAbove (openSquare p θ) v ⊆
      {p.1 + (1 / 2 - (v - p.2) * Real.sin θ) / Real.cos θ,
        p.1 + (-(1 / 2) - (v - p.2) * Real.sin θ) / Real.cos θ,
        p.1 + ((v - p.2) * Real.cos θ - 1 / 2) / Real.sin θ,
        p.1 + ((v - p.2) * Real.cos θ + 1 / 2) / Real.sin θ} := fun x ⟨h1, h2⟩ => by
    have h3 : (x, v) ∉ openSquare p θ := fun h => h2 (open_above p θ v h)
    have h4 : |ucoord p θ (x, v)| = 1 / 2 ∨ |vcoord p θ (x, v)| = 1 / 2 := by
      by_contra hn
      rw [not_or] at hn
      exact h3 ⟨lt_of_le_of_ne h1.1 hn.1, lt_of_le_of_ne h1.2 hn.2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h4 with h4 | h4 <;> rcases (abs_eq (by norm_num)).1 h4 with h5 | h5
    · left; simp only [ucoord] at h5
      field_simp; linear_combination 2 * h5
    · right; left; simp only [ucoord] at h5
      field_simp; linear_combination 2 * h5
    · right; right; left; simp only [vcoord] at h5
      field_simp; linear_combination -2 * h5
    · right; right; right; simp only [vcoord] at h5
      field_simp; linear_combination -2 * h5
  have h0 : volume ({x | (x, v) ∈ unitSquare p θ} \ justAbove (openSquare p θ) v) = 0 :=
    measure_mono_null key (Set.Finite.measure_zero (by simp) _)
  have h1 : volume (justAbove (openSquare p θ) v) = volume {x | (x, v) ∈ unitSquare p θ} :=
    measure_eq_measure_of_null_sdiff (above_closed p θ v) h0
  rw [chord, measureReal_def, measureReal_def, h1]

/-- The part of a line inside a square, for `0 < s`. The offset of the line is `z`. -/
theorem chord_interval {c s z g : ℝ} (hc : 0 < c) (hs : 0 < s) (hsc : s ≤ c) (h1 : c ^ 2 + s ^ 2 = 1)
    (hg1 : g ≤ 1 / c) (hg2 : g ≤ ((c + s) / 2 - |z|) / (c * s)) :
    ∃ a b, g ≤ b - a ∧ ∀ u, a < u → u < b → |u * c + z * s| < 1 / 2 ∧ |-u * s + z * c| < 1 / 2 := by
  have hcs := mul_pos hc hs
  rw [le_div_iff₀ hc] at hg1
  rw [le_div_iff₀ hcs] at hg2
  have z1 := neg_abs_le z
  have z2 := le_abs_self z
  refine ⟨max (-(1 / 2 + z * s) / c) ((z * c - 1 / 2) / s),
    min ((1 / 2 - z * s) / c) ((1 / 2 + z * c) / s), ?_, fun u h2 h3 => ?_⟩
  · rw [le_sub_iff_add_le, le_min_iff]
    constructor <;> rw [← le_sub_iff_add_le', max_le_iff] <;> constructor
    · rw [div_le_iff₀ hc, sub_mul, div_mul_cancel₀ _ hc.ne']; linarith
    · rw [div_le_iff₀ hs, sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ hc]
      nlinarith
    · rw [div_le_iff₀ hc, sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ hs]
      nlinarith
    · rw [div_le_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']
      rcases le_total g 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hsc h]
  · obtain ⟨a1, a2⟩ := max_lt_iff.1 h2
    obtain ⟨b1, b2⟩ := lt_min_iff.1 h3
    rw [div_lt_iff₀ hc] at a1
    rw [div_lt_iff₀ hs] at a2
    rw [lt_div_iff₀ hc] at b1
    rw [lt_div_iff₀ hs] at b2
    constructor <;> rw [abs_lt] <;> constructor <;> linarith

theorem chord_ge_of_interval {p : ℝ × ℝ} {θ v a b : ℝ}
    (h : ∀ u, a < u → u < b → (p.1 + u, v) ∈ openSquare p θ) : b - a ≤ chord p θ v := by
  rcases le_total b a with hab | hab
  · exact (sub_nonpos.2 hab).trans (chord_nonneg _ _ _)
  have h1 : Set.Ioo (p.1 + a) (p.1 + b) ⊆ justAbove (openSquare p θ) v := fun x hx =>
    open_above p θ v (by
      have := h (x - p.1) (by linarith [hx.1]) (by linarith [hx.2])
      rwa [add_sub_cancel] at this)
  have hb : volume (justAbove (openSquare p θ) v) ≠ ⊤ := by
    have h2 : justAbove (openSquare p θ) v ⊆ Set.Icc (p.1 - 1) (p.1 + 1) := fun x hx => by
      obtain ⟨h3, h4⟩ := above_closed p θ v hx
      have e := Real.sin_sq_add_cos_sq θ
      have e2 : (x - p.1) ^ 2 + (v - p.2) ^ 2 = ucoord p θ (x, v) ^ 2 + vcoord p θ (x, v) ^ 2 := by
        simp only [ucoord, vcoord]
        linear_combination -((x - p.1) ^ 2 + (v - p.2) ^ 2) * e
      have e3 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
      have e4 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
      have := abs_le_of_sq_le_sq' (a := x - p.1) (b := 1) (by nlinarith [sq_nonneg (v - p.2)]) one_pos.le
      constructor <;> linarith [this.1, this.2]
    exact ne_top_of_le_ne_top (by simp) (measure_mono h2)
  have h2 := measureReal_mono h1 hb
  rw [Real.volume_real_Ioo_of_le (by linarith)] at h2
  change _ ≤ volume.real _
  linarith

theorem chord_ge {p : ℝ × ℝ} {θ v g : ℝ} (h0 : Real.sin θ ≠ 0) (hsc : |Real.sin θ| ≤ Real.cos θ)
    (hg1 : g ≤ 1 / Real.cos θ)
    (hg2 : g ≤ ((Real.cos θ + |Real.sin θ|) / 2 - |v - p.2|) / (Real.cos θ * |Real.sin θ|)) :
    g ≤ chord p θ v := by
  have hs := abs_pos.2 h0
  have h1 : Real.cos θ ^ 2 + |Real.sin θ| ^ 2 = 1 := by rw [sq_abs]; exact Real.cos_sq_add_sin_sq θ
  obtain ⟨a, b, h2, h3⟩ := chord_interval (hs.trans_le hsc) hs hsc h1 hg1 hg2
  refine h2.trans ?_
  rcases abs_cases (Real.sin θ) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h3
  · refine chord_ge_of_interval fun u h4 h5 => ?_
    obtain ⟨h6, h7⟩ := h3 u h4 h5
    constructor
    · simp only [ucoord]; convert h6 using 2; ring
    · simp only [vcoord]; convert h7 using 2; ring
  · rw [show b - a = -a - -b by ring]
    refine chord_ge_of_interval fun u h4 h5 => ?_
    obtain ⟨h6, h7⟩ := h3 (-u) (by linarith) (by linarith)
    constructor
    · simp only [ucoord]; rw [← abs_neg]; convert h6 using 2; ring
    · simp only [vcoord]; convert h7 using 2; ring

theorem upright_quarters (θ : ℝ) (z : ℤ) : Upright (θ + z * (Real.pi / 2)) ↔ Upright θ := by
  have h : ∀ x, Upright x ↔ Real.sin (2 * x) = 0 := fun x => by
    rw [Real.sin_two_mul, Upright, mul_assoc]; simp
  rw [h, h, show 2 * (θ + z * (Real.pi / 2)) = 2 * θ + z * Real.pi by ring, Real.sin_add_int_mul_pi,
    mul_eq_zero, or_iff_right (zpow_ne_zero _ (by norm_num))]

theorem chord_congr {p : ℝ × ℝ} {θ φ : ℝ} (h : openSquare p φ = openSquare p θ) (v : ℝ) :
    chord p φ v = chord p θ v := by rw [chord, chord, h]

/-- **What one square leaves.** Its chords on the middle lines add up to at least `2 / (1 + w)`, where
`w = |cos θ| + |sin θ|` is its width. -/
theorem chords_ge {m : ℕ} {L θ : ℝ} (hL : L < m + 1) {p : ℝ × ℝ} (h : ¬ Upright θ)
    (hin : unitSquare p θ ⊆ board L) :
    2 / (1 + (|Real.cos θ| + |Real.sin θ|)) ≤ ∑ j ∈ range m, chord p θ (midline m L j) := by
  obtain ⟨z, h1, h2, -⟩ := exists_turn θ
  have hu : ¬ Upright (θ + z * (Real.pi / 2)) := fun hu => h ((upright_quarters θ z).1 hu)
  rw [h2]
  simp only [← chord_congr (quarters p θ z).2]
  rw [← (quarters p θ z).1] at hin
  generalize θ + z * (Real.pi / 2) = φ at *
  have hs0 : Real.sin φ ≠ 0 := fun e => hu (by rw [Upright, e, zero_mul])
  obtain ⟨-, -, y1, y2⟩ := wall hin
  have hcs := Real.cos_sq_add_sin_sq φ
  rw [← sq_abs (Real.sin φ)] at hcs
  have hs := abs_pos.2 hs0
  set s := |Real.sin φ|
  set c := Real.cos φ
  have hc : 0 < c := hs.trans_le h1
  have hc1 : c ≤ 1 := Real.cos_le_one φ
  have hp : 1 < c + s := by nlinarith [mul_pos hc hs]
  have hG1 : 2 / (1 + (c + s)) ≤ 1 / c := by
    rw [div_le_div_iff₀ (by linarith) hc]; linarith
  have hG2 : 2 / (1 + (c + s)) = (c + s - 1) / (c * s) := by
    rw [div_eq_div_iff (by linarith) (mul_pos hc hs).ne']; linear_combination -hcs
  have one : ∀ j ∈ range m, |midline m L j - p.2| ≤ 1 - (c + s) / 2 →
      2 / (1 + (c + s)) ≤ ∑ j ∈ range m, chord p φ (midline m L j) := fun j hj hd => by
    refine le_trans (chord_ge hs0 h1 hG1 ?_) (single_le_sum (fun j _ => chord_nonneg _ _ _) hj)
    rw [hG2]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hc hs).le
  set w := p.2 + (m + 1 - L) / 2 with hw
  have w0 : 0 ≤ w := by linarith
  have f1 := Nat.floor_le w0
  have f2 := Nat.lt_floor_add_one w
  set a := ⌊w⌋₊
  have line : ∀ j : ℕ, midline m L j - p.2 = j + 1 - w := fun j => by rw [midline, hw]; ring
  have ham : a ≤ m := by
    have : (a : ℝ) < (m + 1 : ℕ) := by push_cast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hm : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this] at hL
    push_cast at hL
    linarith
  rcases Nat.eq_zero_or_pos a with ha | ha
  · refine one 0 (mem_range.2 hm) ?_
    rw [ha] at f2
    rw [line, abs_le]
    push_cast at f2 ⊢
    constructor <;> linarith
  have low : midline m L (a - 1) - p.2 = a - w := by rw [line, Nat.cast_pred ha]; ring
  rcases Nat.lt_or_ge a m with hb | hb
  swap
  · have : a = m := le_antisymm ham hb
    refine one (a - 1) (mem_range.2 (by omega)) ?_
    rw [low, abs_le]
    rw [this] at f1 ⊢
    constructor <;> linarith
  by_cases d1 : |midline m L (a - 1) - p.2| ≤ 1 - (c + s) / 2
  · exact one _ (mem_range.2 (by omega)) d1
  by_cases d2 : |midline m L a - p.2| ≤ 1 - (c + s) / 2
  · exact one _ (mem_range.2 hb) d2
  have e1 : |midline m L (a - 1) - p.2| = w - a := by rw [low, abs_of_nonpos (by linarith)]; ring
  have e2 : |midline m L a - p.2| = a + 1 - w := by rw [line, abs_of_nonneg (by linarith)]
  have two : chord p φ (midline m L (a - 1)) + chord p φ (midline m L a) ≤
      ∑ j ∈ range m, chord p φ (midline m L j) := by
    rw [← sum_pair (f := fun j => chord p φ (midline m L j)) (by omega : a - 1 ≠ a)]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => chord_nonneg _ _ _
    rw [mem_insert, mem_singleton] at hj
    exact mem_range.2 (by omega)
  refine le_trans ?_ two
  rcases le_total (1 / c) (((c + s) / 2 - (w - a)) / (c * s)) with g1 | g1
  · have := chord_ge (p := p) (v := midline m L (a - 1)) hs0 h1 le_rfl (by rw [e1]; exact g1)
    linarith [chord_nonneg p φ (midline m L a)]
  rcases le_total (1 / c) (((c + s) / 2 - (a + 1 - w)) / (c * s)) with g2 | g2
  · have := chord_ge (p := p) (v := midline m L a) hs0 h1 le_rfl (by rw [e2]; exact g2)
    linarith [chord_nonneg p φ (midline m L (a - 1))]
  have g3 := chord_ge (p := p) (v := midline m L (a - 1)) hs0 h1 g1 (by rw [e1])
  have g4 := chord_ge (p := p) (v := midline m L a) hs0 h1 g2 (by rw [e2])
  have : 2 / (1 + (c + s)) = ((c + s) / 2 - (w - a)) / (c * s) +
      ((c + s) / 2 - (a + 1 - w)) / (c * s) := by rw [hG2, ← add_div]; ring
  linarith

/-- A square saves at most `3 - 2 √2 = 0.1716`. -/
theorem saving_le {m : ℕ} {L θ : ℝ} (hL : L < m + 1) {p : ℝ × ℝ}
    (hin : unitSquare p θ ⊆ board L) : saving m L p θ ≤ 3 - 2 * √2 := by
  have r0 := Real.sqrt_nonneg 2
  have r1 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  by_cases h : Upright θ
  · rw [saving, upright_once hL h hin]
    nlinarith
  have h1 := chords_ge hL h hin
  have h2 : |Real.cos θ| + |Real.sin θ| ≤ √2 := by
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_abs (Real.cos θ), sq_abs (Real.sin θ), sq_nonneg (|Real.cos θ| - |Real.sin θ|)]
  have h3 : 0 ≤ |Real.cos θ| + |Real.sin θ| := by positivity
  have h4 : 2 / (1 + √2) ≤ 2 / (1 + (|Real.cos θ| + |Real.sin θ|)) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have h5 : 2 / (1 + √2) = 2 * √2 - 2 := by
    rw [div_eq_iff (by linarith)]; nlinarith
  rw [saving]
  linarith

/-- **The gain needs tilted squares.** `m (m + 1 - L)` is at most `(3 - 2 √2) T` for `T` tilted squares. -/
theorem gain_le {m : ℕ} {L : ℝ} (hL0 : 0 ≤ L) (hL : L < m + 1)
    {p : Fin (m * (m + 1)) → ℝ × ℝ} {θ : Fin (m * (m + 1)) → ℝ}
    (P : IsPacking (m * (m + 1)) L p θ) (T : Finset (Fin (m * (m + 1))))
    (hT : ∀ i ∉ T, Upright (θ i)) : m * (m + 1 - L) ≤ (3 - 2 * √2) * T.card := by
  have h1 := exact_budget hL0 hL P T hT
  have h2 : 0 ≤ ∑ j ∈ range m, emptyLen L p θ (midline m L j) :=
    sum_nonneg fun j _ => emptyLen_nonneg _ _ _ _
  have h3 := sum_le_card_nsmul T _ _ fun i _ => saving_le (m := m) hL (P.inside i)
  rw [nsmul_eq_mul] at h3
  linarith

/-- **Lines without tilted squares.** If `Z` middle lines meet no tilted square, then
`Z ≤ (3 - 2 √2) T`, so `T ≥ 5.82 Z`. -/
theorem bare_lines {m : ℕ} {L : ℝ} (hL0 : 0 ≤ L) (hL : L < m + 1)
    {p : Fin (m * (m + 1)) → ℝ × ℝ} {θ : Fin (m * (m + 1)) → ℝ}
    (P : IsPacking (m * (m + 1)) L p θ) (T : Finset (Fin (m * (m + 1))))
    (hT : ∀ i ∉ T, Upright (θ i)) (Z : Finset ℕ) (hZ : Z ⊆ range m)
    (h0 : ∀ j ∈ Z, ∀ i ∈ T, chord (p i) (θ i) (midline m L j) = 0) :
    (Z.card : ℝ) ≤ (3 - 2 * √2) * T.card := by
  have h1 := price hL0 hL P T hT
  have h3 := sum_le_card_nsmul T _ _ fun i _ => saving_le (m := m) hL (P.inside i)
  rw [nsmul_eq_mul] at h3
  have h4 := sum_le_sum_of_subset_of_nonneg hZ
    (f := fun j => 1 - Int.fract (∑ i ∈ T, chord (p i) (θ i) (midline m L j)))
    fun j _ _ => sub_nonneg.2 (Int.fract_lt_one _).le
  have h5 : ∑ j ∈ Z, (1 - Int.fract (∑ i ∈ T, chord (p i) (θ i) (midline m L j))) = Z.card := by
    rw [sum_congr rfl fun j hj => by rw [sum_eq_zero (h0 j hj), Int.fract_zero, sub_zero]]
    simp
  linarith

end

end Theory
