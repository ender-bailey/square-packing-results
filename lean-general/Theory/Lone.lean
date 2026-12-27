import Theory.Corner
import Theory.Mirror

/-!
# Not every tilted square is alone

The statement of `Corner.lean` for a whole packing. A tilted square is **alone** if two middle
lines of each direction meet it on its slanted parts, and on these four lines its next neighbours on
both sides are upright squares or walls. In a packing of `m (m + 1)` squares in a side below `m + 1`
some tilted square is not alone.

The four sides of a square are treated by turning the packing by right angles, so that only neighbours
to the right are needed. The empty lengths to the right of all tilted squares, in all four pictures,
add up to at most twice the empty length of the packing. That is just enough.
-/

namespace Theory

open Sq26 Finset MeasureTheory

/-- The centres after a right angle turn of the board. The angles stay the same. -/
def rot {n : ℕ} (L : ℝ) (p : Fin n → ℝ × ℝ) (i : Fin n) : ℝ × ℝ := ((p i).2, L - (p i).1)

theorem rot_packing {n : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ) :
    IsPacking n L (rot L p) θ := by
  have e1 : ∀ i z, ucoord (rot L p i) (θ i) z = vcoord (p i) (θ i) (L - z.2, z.1) := fun i z => by
    simp only [ucoord, vcoord, rot]; ring
  have e2 : ∀ i z, vcoord (rot L p i) (θ i) z = -ucoord (p i) (θ i) (L - z.2, z.1) := fun i z => by
    simp only [ucoord, vcoord, rot]; ring
  have ho : ∀ i z, z ∈ openSquare (rot L p i) (θ i) → (L - z.2, z.1) ∈ openSquare (p i) (θ i) :=
    fun i z ⟨h1, h2⟩ => by
      rw [e1] at h1
      rw [e2, abs_neg] at h2
      exact ⟨h2, h1⟩
  refine ⟨fun i z ⟨h1, h2⟩ => ?_, fun i j hij => Set.disjoint_left.2 fun z h1 h2 =>
    Set.disjoint_left.1 (P.disjoint i j hij) (ho i z h1) (ho j z h2)⟩
  rw [e1] at h1
  rw [e2, abs_neg] at h2
  obtain ⟨a, b, c, d⟩ := P.inside i (show (L - z.2, z.1) ∈ unitSquare (p i) (θ i) from ⟨h2, h1⟩)
  dsimp only at a b c d
  exact ⟨c, d, by linarith, by linarith⟩

/-- Just above height `v`, square `i` ends at `r` and the next thing to its right starts at `a`. That is
the wall or an upright square, a square outside `T`. -/
def RightGap {n : ℕ} (L : ℝ) (p : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (T : Finset (Fin n)) (i : Fin n)
    (v r a : ℝ) : Prop :=
  IsLUB (justAbove (openSquare (p i) (θ i)) v) r ∧ r ≤ a ∧
    (∀ t, Disjoint (Set.Ioo r a) (justAbove (openSquare (p t) (θ t)) v)) ∧
    (a = L ∨ ∃ t ∉ T, (p t).2 - 1 / 2 ≤ v ∧ v < (p t).2 + 1 / 2 ∧ a = (p t).1 - 1 / 2)

/-- Middle lines `j` and `j + 1` meet square `i` on its slanted parts, and on both the next thing to its
right is a wall or an upright square. -/
def AloneRight {n : ℕ} (m : ℕ) (L : ℝ) (p : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (T : Finset (Fin n))
    (i : Fin n) : Prop :=
  ∃ j, j + 1 < m ∧
    |midline m L j + 1 / 2 - (p i).2| < (|Real.cos (θ i)| + |Real.sin (θ i)| - 1) / 2 ∧
    (∃ r a, RightGap L p θ T i (midline m L j) r a) ∧
    ∃ r a, RightGap L p θ T i (midline m L (j + 1)) r a

/-- The same on all four sides. -/
def Alone {n : ℕ} (m : ℕ) (L : ℝ) (p : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (T : Finset (Fin n))
    (i : Fin n) : Prop :=
  AloneRight m L p θ T i ∧ AloneRight m L (rot L p) θ T i ∧
    AloneRight m L (rot L (rot L p)) θ T i ∧ AloneRight m L (rot L (rot L (rot L p))) θ T i

/-- The right end of a tilted square at height `p.2 + z`. -/
noncomputable def rightEnd (θ z : ℝ) : ℝ :=
  min ((1 / 2 - z * Real.sin θ) / Real.cos θ) ((1 / 2 + z * Real.cos θ) / Real.sin θ)

theorem trace_tilted {θ : ℝ} (hs : 0 < Real.sin θ) (hc : 0 < Real.cos θ) (p : ℝ × ℝ) {v : ℝ}
    (hz : |v - p.2| < (Real.cos θ + Real.sin θ) / 2) :
    ∃ l < p.1 + rightEnd θ (v - p.2), Set.Ioo l (p.1 + rightEnd θ (v - p.2)) ⊆
      justAbove (openSquare p θ) v ∧ ∀ x ∈ justAbove (openSquare p θ) v,
        x ≤ p.1 + rightEnd θ (v - p.2) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  obtain ⟨z1, z2⟩ := abs_lt.1 hz
  unfold rightEnd
  set z := v - p.2 with hzdef
  set s := Real.sin θ with hsdef
  set c := Real.cos θ with hcdef
  refine ⟨p.1 + max (-(1 / 2 + z * s) / c) ((z * c - 1 / 2) / s), ?_, fun x ⟨h1, h2⟩ => ?_,
    fun x hx => ?_⟩
  · rw [add_lt_add_iff_left, max_lt_iff, lt_min_iff, lt_min_iff, div_lt_div_iff_of_pos_right hc,
      div_lt_div_iff_of_pos_right hs, div_lt_div_iff₀ hc hs, div_lt_div_iff₀ hs hc]
    refine ⟨⟨by linarith, ?_⟩, ?_, by linarith⟩ <;> nlinarith
  · rw [← lt_sub_iff_add_lt', max_lt_iff, div_lt_iff₀ hc, div_lt_iff₀ hs] at h1
    rw [← sub_lt_iff_lt_add', lt_min_iff, lt_div_iff₀ hc, lt_div_iff₀ hs] at h2
    refine open_above p θ v ⟨?_, ?_⟩
    · simp only [ucoord]
      rw [← hcdef, ← hsdef, ← hzdef, abs_lt]; constructor <;> linarith [h1.1, h2.1]
    · simp only [vcoord]
      rw [← hcdef, ← hsdef, ← hzdef, abs_lt]; constructor <;> linarith [h1.2, h2.2]
  · obtain ⟨h1, h2⟩ := above_closed p θ v hx
    simp only [ucoord, vcoord] at h1 h2
    rw [← hcdef, ← hsdef, ← hzdef] at h1 h2
    have h1 := abs_le.1 h1
    have h2 := abs_le.1 h2
    rw [← sub_le_iff_le_add', le_min_iff, le_div_iff₀ hc, le_div_iff₀ hs]
    constructor <;> linarith [h1.2, h2.1]

theorem RightGap.end_eq {n : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} {T : Finset (Fin n)}
    {i : Fin n} {v r a : ℝ} (H : RightGap L p θ T i v r a) (hs : 0 < Real.sin (θ i))
    (hc : 0 < Real.cos (θ i)) (hz : |v - (p i).2| < (Real.cos (θ i) + Real.sin (θ i)) / 2) :
    r = (p i).1 + rightEnd (θ i) (v - (p i).2) := by
  obtain ⟨l, h1, h2, h3⟩ := trace_tilted hs hc (p i) hz
  refine H.1.unique ⟨h3, fun b hb => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, h4, h5⟩ := exists_between (max_lt h1 hlt)
  exact absurd (hb (h2 ⟨(le_max_left _ _).trans_lt h4, h5⟩)) (not_le.2 ((le_max_right _ _).trans_lt h4))

/-- On one line the gaps to the right of different squares do not overlap. -/
theorem gaps_le {n : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) (T : Finset (Fin n)) (v : ℝ)
    (S : Finset (Fin n)) (hs : ∀ i ∈ S, 0 < Real.sin (θ i)) (hc : ∀ i ∈ S, 0 < Real.cos (θ i))
    (hz : ∀ i ∈ S, |v - (p i).2| < (Real.cos (θ i) + Real.sin (θ i)) / 2) (r a : Fin n → ℝ)
    (H : ∀ i ∈ S, RightGap L p θ T i v (r i) (a i)) :
    ∑ i ∈ S, (a i - r i) ≤ emptyLen L p θ v := by
  classical
  have disj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ r j → Disjoint (Set.Ioo (r i) (a i))
      (Set.Ioo (r j) (a j)) := fun i hi j hj hij hr => Set.disjoint_left.2 fun x ⟨x1, x2⟩ ⟨x3, x4⟩ => by
    obtain ⟨l, h1, h2, -⟩ := trace_tilted (hs i hi) (hc i hi) (p i) (hz i hi)
    obtain ⟨l', h1', h2', -⟩ := trace_tilted (hs j hj) (hc j hj) (p j) (hz j hj)
    rw [← (H i hi).end_eq (hs i hi) (hc i hi) (hz i hi)] at h1 h2
    rw [← (H j hj).end_eq (hs j hj) (hc j hj) (hz j hj)] at h1' h2'
    rcases hr.eq_or_lt with e | hr
    · obtain ⟨y, y1, y2⟩ := exists_between (max_lt h1 (e ▸ h1' : l' < r i))
      exact Set.disjoint_left.1 (above_disjoint (P.disjoint i j hij) v)
        (h2 ⟨(le_max_left _ _).trans_lt y1, y2⟩) (h2' ⟨(le_max_right _ _).trans_lt y1, e ▸ y2⟩)
    · obtain ⟨y, y1, y2⟩ := exists_between (max_lt h1' hr)
      exact Set.disjoint_left.1 ((H i hi).2.2.1 j) ⟨(le_max_right _ _).trans_lt y1, by linarith⟩
        (h2' ⟨(le_max_left _ _).trans_lt y1, y2⟩)
  have sub : (⋃ i ∈ S, Set.Ioo (r i) (a i)) ⊆
      Set.Icc 0 L \ ⋃ i, justAbove (openSquare (p i) (θ i)) v := by
    refine Set.iUnion₂_subset fun i hi x hx => ⟨⟨?_, ?_⟩, fun h => ?_⟩
    · obtain ⟨l, h1, h2, -⟩ := trace_tilted (hs i hi) (hc i hi) (p i) (hz i hi)
      rw [← (H i hi).end_eq (hs i hi) (hc i hi) (hz i hi)] at h1 h2
      obtain ⟨y, y1, y2⟩ := exists_between h1
      linarith [(above_sub (P.inside i) (h2 ⟨y1, y2⟩)).1, hx.1]
    · rcases (H i hi).2.2.2 with e | ⟨t, -, -, -, e⟩
      · linarith [hx.2]
      · linarith [hx.2, (centre_in (P.inside t)).1.2]
    · obtain ⟨t, ht⟩ := Set.mem_iUnion.1 h
      exact Set.disjoint_left.1 ((H i hi).2.2.1 t) hx ht
  have h1 : volume.real (⋃ i ∈ S, Set.Ioo (r i) (a i)) = ∑ i ∈ S, (a i - r i) := by
    rw [measureReal_biUnion_finset (fun i hi j hj hij => ?_) (fun i _ => measurableSet_Ioo)
      (fun i _ => by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)]
    · exact sum_congr rfl fun i hi => Real.volume_real_Ioo_of_le (H i hi).2.1
    · rcases le_total (r i) (r j) with h | h
      · exact disj i hi j hj hij h
      · exact (disj j hj i hi hij.symm h).symm
  rw [← h1]
  exact measureReal_mono sub (ne_top_of_le_ne_top (by simp : volume (Set.Icc 0 L) ≠ ⊤)
    (measure_mono Set.sdiff_subset))

/-- One corner: the gap to the right on the upper line, and the gap above on the right line, which is a
gap to the right in the turned picture. -/
theorem corner_of_gaps {n : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) (T : Finset (Fin n)) (hT : ∀ i ∉ T, Upright (θ i)) {i : Fin n} (hi : i ∈ T)
    (hs : 0 < Real.sin (θ i)) (hc : 0 < Real.cos (θ i)) {v v' r a r' a' : ℝ} (hv : v ≤ L) (hv' : 0 ≤ v')
    (z1 : |v - 1 / 2 - (p i).2| < (Real.cos (θ i) + Real.sin (θ i) - 1) / 2)
    (z2 : |v' + 1 / 2 - (rot L p i).2| < (Real.cos (θ i) + Real.sin (θ i) - 1) / 2)
    (H : RightGap L p θ T i v r a) (H' : RightGap L (rot L p) θ T i v' r' a') :
    Real.cos (θ i) * ((rot L p i).2 - v') + Real.sin (θ i) * (v - (p i).2) - 1 / 2 ≤
      ((a - r) + (a' - r')) * max (Real.cos (θ i)) (Real.sin (θ i)) := by
  have hcs := Real.cos_sq_add_sin_sq (θ i)
  have hs1 := Real.sin_le_one (θ i)
  have hc1 := Real.cos_le_one (θ i)
  have b1 := abs_lt.1 z1
  have b2 := abs_lt.1 z2
  have er := H.end_eq hs hc (abs_lt.2 ⟨by linarith, by linarith⟩)
  have er' := H'.end_eq hs hc (abs_lt.2 ⟨by linarith, by linarith⟩)
  have q1 : rightEnd (θ i) (v - (p i).2) =
      exitX (Real.cos (θ i)) (Real.sin (θ i)) (v - (p i).2) := by
    rw [rightEnd, exitX, min_eq_left]
    · rw [mul_comm]
    · rw [div_le_div_iff₀ hc hs]; nlinarith
  have q2 : rightEnd (θ i) (v' - (rot L p i).2) =
      exitY (Real.cos (θ i)) (Real.sin (θ i)) ((rot L p i).2 - v') := by
    rw [rightEnd, exitY, min_eq_right]
    · congr 1; ring
    · rw [div_le_div_iff₀ hs hc]; nlinarith
  have shift : ∀ t ∉ T, ∀ x y : ℝ, x = (p t).1 - (p i).1 → y = (p t).2 - (p i).2 →
      Disjoint (openSquare (0, 0) (θ i)) (box (x, y)) := fun t ht x y hx hy => by
    have h := P.disjoint i t fun e => ht (e ▸ hi)
    rw [(hT t ht).square] at h
    refine Set.disjoint_left.2 fun z ⟨h1, h2⟩ ⟨h3, h4⟩ =>
      Set.disjoint_left.1 h (show (z.1 + (p i).1, z.2 + (p i).2) ∈ _ from ⟨?_, ?_⟩) ⟨?_, ?_⟩
    · convert h1 using 2; simp only [ucoord]; ring
    · convert h2 using 2; simp only [vcoord]; ring
    · convert h3 using 2; dsimp only; rw [hx]; ring
    · convert h4 using 2; dsimp only; rw [hy]; ring
  refine corner_cost_max hs hc (by linarith) (by linarith) ?_
  obtain ⟨-, h1, -, h2⟩ := H
  obtain ⟨-, h1', -, h2'⟩ := H'
  have R1 : (rot L p i).1 = (p i).2 := rfl
  have R2 : ∀ t, (rot L p t).2 = L - (p t).1 := fun t => rfl
  have R3 : ∀ t, (rot L p t).1 = (p t).2 := fun t => rfl
  rw [q1] at er
  rw [q2] at er'
  rcases h2 with e | ⟨t, t0, t1, t2, e⟩
  · exact ⟨a - (p i).1, 0, 0, a' - (p i).2, by linarith, by linarith, by linarith,
      by linarith [R1], .inl (by linarith [R2 i])⟩
  rcases h2' with e' | ⟨t', t0', t1', t2', e'⟩
  · exact ⟨a - (p i).1, 0, 0, a' - (p i).2, by linarith, by linarith, by linarith,
      by linarith [R1], .inr (.inl (by linarith))⟩
  rw [R2] at t1' t2'
  rw [R3] at e'
  refine ⟨a - (p i).1, (p t).2 - 1 / 2 - (p i).2, (p t').1 - 1 / 2 - (p i).1, a' - (p i).2,
    by linarith, by linarith, by linarith, by linarith [R1], .inr (.inr ⟨by linarith, by linarith,
      by linarith [R2 i], by linarith [R2 i], shift t t0 _ _ (by linarith) (by linarith),
      shift t' t0' _ _ (by linarith) (by linarith), ?_⟩)⟩
  by_cases htt : t = t'
  · subst htt
    exact .inl ⟨by linarith, by linarith⟩
  · right
    have h := P.disjoint t t' htt
    rw [(hT t t0).square, (hT t' t0').square] at h
    refine Set.disjoint_left.2 fun z ⟨h3, h4⟩ ⟨h5, h6⟩ =>
      Set.disjoint_left.1 h (show (z.1 + (p i).1, z.2 + (p i).2) ∈ _ from ⟨?_, ?_⟩) ⟨?_, ?_⟩
    · convert h3 using 2; dsimp only; linarith
    · convert h4 using 2; dsimp only; ring
    · convert h5 using 2; dsimp only; ring
    · convert h6 using 2; dsimp only; linarith

/-- In one picture the gaps at both lines of all alone squares fit into the empty length. -/
theorem picture_sum {n m : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) (T : Finset (Fin n))
    (hs : ∀ i ∈ T, 0 < Real.sin (θ i)) (hc : ∀ i ∈ T, 0 < Real.cos (θ i))
    (j : Fin n → ℕ) (hj : ∀ i ∈ T, j i + 1 < m)
    (hz : ∀ i ∈ T, |midline m L (j i) + 1 / 2 - (p i).2| <
      (Real.cos (θ i) + Real.sin (θ i) - 1) / 2) (r a r' a' : Fin n → ℝ)
    (H : ∀ i ∈ T, RightGap L p θ T i (midline m L (j i)) (r i) (a i))
    (H' : ∀ i ∈ T, RightGap L p θ T i (midline m L (j i + 1)) (r' i) (a' i)) :
    ∑ i ∈ T, ((a i - r i) + (a' i - r' i)) ≤ ∑ l ∈ range m, emptyLen L p θ (midline m L l) := by
  have e : ∑ i ∈ T, ((a i - r i) + (a' i - r' i)) = ∑ l ∈ range m, ∑ i ∈ T,
      if j i = l ∨ j i + 1 = l then (if j i = l then a i else a' i) - (if j i = l then r i else r' i)
        else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have h1 : ∀ l, (if j i = l ∨ j i + 1 = l then (if j i = l then a i else a' i) -
        (if j i = l then r i else r' i) else 0) =
        (if j i = l then a i - r i else 0) + (if j i + 1 = l then a' i - r' i else 0) := fun l => by
      by_cases h1 : j i = l
      · have : ¬ j i + 1 = l := by omega
        simp [h1]
      · simp [h1]
    have h2 := hj i hi
    have h3 : j i < m := by omega
    simp only [h1, sum_add_distrib, sum_ite_eq, mem_range, h2, h3, ite_true]
  rw [e]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_filter]
  have hw : ∀ i, Real.cos (θ i) + Real.sin (θ i) ≤ 3 / 2 := fun i => by
    nlinarith [Real.cos_sq_add_sin_sq (θ i), sq_nonneg (Real.cos (θ i) - Real.sin (θ i))]
  refine gaps_le P T _ _ (fun i hi => hs i (mem_filter.1 hi).1)
    (fun i hi => hc i (mem_filter.1 hi).1) (fun i hi => ?_) _ _ (fun i hi => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hi
    have h3 := abs_lt.1 (hz i h1)
    have h4 := hw i
    rcases h2 with rfl | rfl
    · rw [abs_lt]; constructor <;> linarith
    · have : midline m L (j i + 1) = midline m L (j i) + 1 := by
        simp only [midline]; push_cast; ring
      rw [this, abs_lt]; constructor <;> linarith
  · obtain ⟨h1, h2⟩ := mem_filter.1 hi
    by_cases h3 : j i = l
    · simp only [h3, ite_true]; exact h3 ▸ H i h1
    · simp only [h3, ite_false]; exact (h2.resolve_left h3) ▸ H' i h1

/-- A tilted square of width `w` saves at most `(w - 1) / (w + 1)`. -/
theorem saving_le_width {m : ℕ} {L θ : ℝ} (hL : L < m + 1) {p : ℝ × ℝ} (h : ¬ Upright θ)
    (hin : unitSquare p θ ⊆ board L) :
    saving m L p θ ≤ (|Real.cos θ| + |Real.sin θ| - 1) / (|Real.cos θ| + |Real.sin θ| + 1) := by
  have h1 := chords_ge hL h hin
  have h2 : 0 < |Real.cos θ| + |Real.sin θ| + 1 := by positivity
  have : (|Real.cos θ| + |Real.sin θ| - 1) / (|Real.cos θ| + |Real.sin θ| + 1) =
      1 - 2 / (1 + (|Real.cos θ| + |Real.sin θ|)) := by
    rw [add_comm 1]; field_simp; ring
  rw [this, saving]
  linarith

/-- The two heights in opposite pictures add up to one. -/
theorem heights_one {m j j' : ℕ} {L y W : ℝ} (hW : W < 1)
    (h : |midline m L j + 1 / 2 - y| < W / 2) (h' : |midline m L j' + 1 / 2 - (L - y)| < W / 2) :
    midline m L j + midline m L j' = L - 1 := by
  have h1 := abs_lt.1 h
  have h2 := abs_lt.1 h'
  simp only [midline] at *
  have h3 : ((j + j' + 2 - m : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h4 : (-1 : ℝ) < ((j + j' + 2 - m : ℤ) : ℝ) := by push_cast; linarith
  have h5 : (j + j' + 2 - m : ℤ) = 0 := by
    have : (j + j' + 2 - m : ℤ) < 1 := by exact_mod_cast h3
    have : (-1 : ℤ) < (j + j' + 2 - m : ℤ) := by exact_mod_cast h4
    omega
  have h6 : (j + j' + 2 - m : ℝ) = 0 := by exact_mod_cast h5
  linarith

theorem rot_four {n : ℕ} (L : ℝ) (p : Fin n → ℝ × ℝ) : rot L (rot L (rot L (rot L p))) = p := by
  funext i
  simp only [rot, sub_sub_cancel]

set_option maxHeartbeats 1600000 in
-- four pictures with their data
/-- `not_all_alone` with all tilts between 0° and 90°. -/
theorem not_all_alone_aux {m : ℕ} (hm : 0 < m) {L : ℝ} (hL0 : 0 ≤ L) (hL : L < m + 1)
    {p : Fin (m * (m + 1)) → ℝ × ℝ} {θ : Fin (m * (m + 1)) → ℝ}
    (P : IsPacking (m * (m + 1)) L p θ) (T : Finset (Fin (m * (m + 1))))
    (hT : ∀ i ∉ T, Upright (θ i)) (hs : ∀ i ∈ T, 0 < Real.sin (θ i))
    (hc : ∀ i ∈ T, 0 < Real.cos (θ i)) : ¬ ∀ i ∈ T, Alone m L p θ T i := by
  intro H
  have ab : ∀ i ∈ T, |Real.cos (θ i)| + |Real.sin (θ i)| = Real.cos (θ i) + Real.sin (θ i) :=
    fun i hi => by rw [abs_of_pos (hc i hi), abs_of_pos (hs i hi)]
  have hw : ∀ i, Real.cos (θ i) + Real.sin (θ i) ≤ 3 / 2 := fun i => by
    nlinarith [Real.cos_sq_add_sin_sq (θ i), sq_nonneg (Real.cos (θ i) - Real.sin (θ i))]
  have w1 : ∀ i ∈ T, 1 < Real.cos (θ i) + Real.sin (θ i) := fun i hi => by
    nlinarith [Real.cos_sq_add_sin_sq (θ i), mul_pos (hc i hi) (hs i hi), hc i hi, hs i hi]
  have P1 := rot_packing P
  have P2 := rot_packing P1
  have P3 := rot_packing P2
  -- the data of one picture
  have pick : ∀ q : Fin (m * (m + 1)) → ℝ × ℝ, (∀ i ∈ T, AloneRight m L q θ T i) →
      ∃ (j : Fin (m * (m + 1)) → ℕ) (r a r' a' : Fin (m * (m + 1)) → ℝ), ∀ i ∈ T, j i + 1 < m ∧
        |midline m L (j i) + 1 / 2 - (q i).2| < (Real.cos (θ i) + Real.sin (θ i) - 1) / 2 ∧
        RightGap L q θ T i (midline m L (j i)) (r i) (a i) ∧
        RightGap L q θ T i (midline m L (j i + 1)) (r' i) (a' i) := fun q h => by
    have : ∀ i, ∃ (j : ℕ) (r a r' a' : ℝ), i ∈ T → j + 1 < m ∧
        |midline m L j + 1 / 2 - (q i).2| < (Real.cos (θ i) + Real.sin (θ i) - 1) / 2 ∧
        RightGap L q θ T i (midline m L j) r a ∧
        RightGap L q θ T i (midline m L (j + 1)) r' a' := fun i => by
      by_cases hi : i ∈ T
      · obtain ⟨j, h1, h2, ⟨r, a, h3⟩, r', a', h4⟩ := h i hi
        exact ⟨j, r, a, r', a', fun _ => ⟨h1, ab i hi ▸ h2, h3, h4⟩⟩
      · exact ⟨0, 0, 0, 0, 0, fun h => absurd h hi⟩
    choose j r a r' a' h using this
    exact ⟨j, r, a, r', a', h⟩
  obtain ⟨j0, r0, a0, s0, b0, H0⟩ := pick p fun i hi => (H i hi).1
  obtain ⟨j1, r1, a1, s1, b1, H1⟩ := pick _ fun i hi => (H i hi).2.1
  obtain ⟨j2, r2, a2, s2, b2, H2⟩ := pick _ fun i hi => (H i hi).2.2.1
  obtain ⟨j3, r3, a3, s3, b3, H3⟩ := pick _ fun i hi => (H i hi).2.2.2
  have side : ∀ q : Fin (m * (m + 1)) → ℝ × ℝ, IsPacking (m * (m + 1)) L q θ →
      ∀ (j : Fin (m * (m + 1)) → ℕ) (r a r' a' : Fin (m * (m + 1)) → ℝ), (∀ i ∈ T, j i + 1 < m ∧
        |midline m L (j i) + 1 / 2 - (q i).2| < (Real.cos (θ i) + Real.sin (θ i) - 1) / 2 ∧
        RightGap L q θ T i (midline m L (j i)) (r i) (a i) ∧
        RightGap L q θ T i (midline m L (j i + 1)) (r' i) (a' i)) →
      ∑ i ∈ T, ((a i - r i) + (a' i - r' i)) ≤ ∑ i ∈ T, (Real.cos (θ i) + Real.sin (θ i) - 1) /
        (Real.cos (θ i) + Real.sin (θ i) + 1) - m * (m + 1 - L) := fun q Q j r a r' a' h => by
    refine (picture_sum Q T hs hc j (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1)
      r a r' a' (fun i hi => (h i hi).2.2.1) fun i hi => (h i hi).2.2.2).trans ?_
    rw [exact_budget hL0 hL Q T hT]
    refine sub_le_sub_right (sum_le_sum fun i hi => ?_) _
    rw [← ab i hi]
    exact saving_le_width hL (mul_pos (hs i hi) (hc i hi)).ne' (Q.inside i)
  have E0 := side _ P _ _ _ _ _ H0
  have E1 := side _ P1 _ _ _ _ _ H1
  have E2 := side _ P2 _ _ _ _ _ H2
  have E3 := side _ P3 _ _ _ _ _ H3
  -- one corner, between a picture and the next one
  have corner : ∀ q : Fin (m * (m + 1)) → ℝ × ℝ, IsPacking (m * (m + 1)) L q θ → ∀ i ∈ T,
      ∀ (j j' : ℕ) (r a r' a' : ℝ),
      |midline m L j + 1 / 2 - (q i).2| < (Real.cos (θ i) + Real.sin (θ i) - 1) / 2 →
      |midline m L j' + 1 / 2 - (rot L q i).2| < (Real.cos (θ i) + Real.sin (θ i) - 1) / 2 →
      RightGap L q θ T i (midline m L (j + 1)) r a →
      RightGap L (rot L q) θ T i (midline m L j') r' a' →
      Real.cos (θ i) * ((rot L q i).2 - midline m L j') +
        Real.sin (θ i) * (midline m L j + 1 - (q i).2) - 1 / 2 ≤
        ((a - r) + (a' - r')) * max (Real.cos (θ i)) (Real.sin (θ i)) :=
    fun q Q i hi j j' r a r' a' z1 z2 G G' => by
      have e : midline m L (j + 1) = midline m L j + 1 := by
        simp only [midline]; push_cast; ring
      rw [e] at G
      obtain ⟨-, -, -, y1⟩ := wall (Q.inside i)
      obtain ⟨-, -, x1, -⟩ := wall ((rot_packing Q).inside i)
      rw [abs_of_pos (hs i hi)] at x1 y1
      have b1 := abs_lt.1 z1
      have b2 := abs_lt.1 z2
      refine corner_of_gaps Q T hT hi (hs i hi) (hc i hi) ?_ ?_
        (by convert z1 using 2; ring) z2 G G'
      · linarith
      · linarith
  have each : ∀ i ∈ T, 4 * ((Real.cos (θ i) + Real.sin (θ i) - 1) /
      (Real.cos (θ i) + Real.sin (θ i) + 1)) ≤ ((a0 i - r0 i) + (b0 i - s0 i)) +
      ((a1 i - r1 i) + (b1 i - s1 i)) + ((a2 i - r2 i) + (b2 i - s2 i)) +
      ((a3 i - r3 i) + (b3 i - s3 i)) := fun i hi => by
    obtain ⟨u0, z0, g0, k0⟩ := H0 i hi
    obtain ⟨u1, z1, g1, k1⟩ := H1 i hi
    obtain ⟨u2, z2, g2, k2⟩ := H2 i hi
    obtain ⟨u3, z3, g3, k3⟩ := H3 i hi
    have c0 := corner p P i hi _ _ _ _ _ _ z0 z1 k0 g1
    have c1 := corner _ P1 i hi _ _ _ _ _ _ z1 z2 k1 g2
    have c2 := corner _ P2 i hi _ _ _ _ _ _ z2 z3 k2 g3
    have c3 := corner _ P3 i hi _ _ _ _ _ _ z3 (by rw [rot_four]; exact z0) k3
      (by rw [rot_four]; exact g0)
    rw [rot_four] at c3
    have hw' := hw i
    have q1 := heights_one (by linarith) z0 (show |_ + 1 / 2 - (L - (p i).2)| < _ from z2)
    have q2 := heights_one (by linarith) z1
      (show |_ + 1 / 2 - (L - (rot L p i).2)| < _ from z3)
    have R2 : (rot L (rot L p) i).2 = L - (p i).2 := rfl
    have R3 : (rot L (rot L (rot L p)) i).2 = L - (rot L p i).2 := rfl
    rw [R2] at c1 c2
    rw [R3] at c2 c3
    have M0 : 0 < max (Real.cos (θ i)) (Real.sin (θ i)) := lt_max_of_lt_left (hc i hi)
    have M1 : max (Real.cos (θ i)) (Real.sin (θ i)) ≤ 1 :=
      max_le (Real.cos_le_one _) (Real.sin_le_one _)
    have w0 := w1 i hi
    set G := ((a0 i - r0 i) + (b0 i - s0 i)) + ((a1 i - r1 i) + (b1 i - s1 i)) +
      ((a2 i - r2 i) + (b2 i - s2 i)) + ((a3 i - r3 i) + (b3 i - s3 i)) with hG
    have tot : 2 * (Real.cos (θ i) + Real.sin (θ i) - 1) ≤
        G * max (Real.cos (θ i)) (Real.sin (θ i)) := by
      have e2 : midline m L (j2 i) = L - 1 - midline m L (j0 i) := by linarith
      have e3 : midline m L (j3 i) = L - 1 - midline m L (j1 i) := by linarith
      rw [e2] at c1 c2
      rw [e3] at c2 c3
      rw [hG]
      linarith
    have G0 : 0 < G := pos_of_mul_pos_left (by linarith) M0.le
    have G1 : 2 * (Real.cos (θ i) + Real.sin (θ i) - 1) ≤ G := by nlinarith
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have total := sum_le_sum each
  simp only [sum_add_distrib, ← mul_sum] at total E0 E1 E2 E3
  have : 0 < (m : ℝ) * (m + 1 - L) := mul_pos (by exact_mod_cast hm) (by linarith)
  linarith

theorem AloneRight.turn {n m : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ φ : Fin n → ℝ} {T : Finset (Fin n)}
    {i : Fin n} (h : ∀ q t, openSquare q (φ t) = openSquare q (θ t))
    (hw : |Real.cos (φ i)| + |Real.sin (φ i)| = |Real.cos (θ i)| + |Real.sin (θ i)|)
    (H : AloneRight m L p θ T i) : AloneRight m L p φ T i := by
  simpa only [AloneRight, RightGap, h, hw] using H

/-- Every square has an angle whose sine and cosine are positive, unless it is upright. -/
theorem exists_positive_angle (θ : ℝ) : ∃ φ, (∀ q, unitSquare q φ = unitSquare q θ) ∧
    (∀ q, openSquare q φ = openSquare q θ) ∧ (Upright φ ↔ Upright θ) ∧
    |Real.cos φ| + |Real.sin φ| = |Real.cos θ| + |Real.sin θ| ∧
    (¬ Upright θ → 0 < Real.sin φ ∧ 0 < Real.cos φ) := by
  obtain ⟨z, h1, h2, -⟩ := exists_turn θ
  have hc := (abs_nonneg _).trans h1
  have hu := upright_quarters θ z
  have hq := fun q => quarters q θ z
  generalize θ + z * (Real.pi / 2) = φ at *
  rcases lt_or_ge (Real.sin φ) 0 with h | h
  · have q1 := fun q => quarters q φ 1
    have q2 := upright_quarters φ 1
    simp only [Int.cast_one, one_mul] at q1 q2
    refine ⟨φ + Real.pi / 2, fun q => (q1 q).1.trans (hq q).1, fun q => (q1 q).2.trans (hq q).2,
      q2.trans hu, ?_, fun hn => ?_⟩
    · rw [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, abs_neg, abs_of_nonneg hc, h2, add_comm]
    · rw [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
      exact ⟨(abs_pos.2 h.ne).trans_le h1, by linarith⟩
  · refine ⟨φ, fun q => (hq q).1, fun q => (hq q).2, hu, by rw [h2, abs_of_nonneg hc], fun hn => ?_⟩
    have h3 : 0 < Real.sin φ := h.lt_of_ne fun e => hn (hu.1 (by rw [Upright, ← e, zero_mul]))
    exact ⟨h3, (abs_pos.2 h3.ne').trans_le h1⟩

/-- **Theorem 4 for a packing.** In a packing of `m (m + 1)` unit squares in a square of side less than
`m + 1`, with the squares outside `T` upright, some square of `T` is not alone. -/
theorem not_all_alone {m : ℕ} (hm : 0 < m) {L : ℝ} (hL0 : 0 ≤ L) (hL : L < m + 1)
    {p : Fin (m * (m + 1)) → ℝ × ℝ} {θ : Fin (m * (m + 1)) → ℝ}
    (P : IsPacking (m * (m + 1)) L p θ) (T : Finset (Fin (m * (m + 1))))
    (hT : ∀ i ∉ T, Upright (θ i)) : ∃ i ∈ T, ¬ Alone m L p θ T i := by
  by_contra hcon
  have hcon : ∀ i ∈ T, Alone m L p θ T i := fun i hi => by
    by_contra h
    exact hcon ⟨i, hi, h⟩
  choose φ h1 h2 h3 h4 h5 using fun i => exists_positive_angle (θ i)
  have tilted : ∀ i ∈ T, ¬ Upright (θ i) := fun i hi hu => by
    obtain ⟨j, -, h, -⟩ := (hcon i hi).1
    have h1 := (abs_nonneg _).trans_lt h
    rcases mul_eq_zero.1 hu with e | e <;> rw [e, abs_zero] at h1
    · linarith [Real.abs_cos_le_one (θ i)]
    · linarith [Real.abs_sin_le_one (θ i)]
  have Q : IsPacking (m * (m + 1)) L p φ := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [h1]; exact P.inside i
    · rw [h2, h2]; exact P.disjoint i j hij
  refine not_all_alone_aux hm hL0 hL Q T (fun i hi => (h3 i).2 (hT i hi))
    (fun i hi => (h5 i (tilted i hi)).1) (fun i hi => (h5 i (tilted i hi)).2) fun i hi => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hcon i hi
  have h : ∀ q t, openSquare q (φ t) = openSquare q (θ t) := fun q t => h2 t q
  exact ⟨g1.turn h (h4 i), g2.turn h (h4 i), g3.turn h (h4 i), g4.turn h (h4 i)⟩

end Theory
