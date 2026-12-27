import Theory.Mirror
import Theory.Quarter
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# How far the rows of a packing can bend

Sort the centres by height. Two centres in one group of `k - 1` differ by less than the sum of the
`k - 1` largest deficits, where a square of tilt `t` has deficit `1 - cos t - sin t + 2 sin t cos t`.
Nothing is assumed about where the squares are.
-/

namespace Theory

open Sq26 Finset

noncomputable section

/-- How long the heights are at which a horizontal line cuts a segment of length 1 from a square. -/
def reach (θ : ℝ) : ℝ := |Real.cos θ| + |Real.sin θ| - 2 * |Real.cos θ| * |Real.sin θ|

theorem sign_of (x : ℝ) : ∃ σ : ℝ, |σ| = 1 ∧ σ * x = |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1, abs_one, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by rw [abs_neg, abs_one], by rw [abs_of_nonpos h]; ring⟩

theorem mix {c l u X : ℝ} (hc : |c| ≤ 1) (hl : |l| < 1) (hX : |X| = |l| * ((1 - |c|) / 2)) :
    (|u| ≤ 1 / 2 → |X + u * c| ≤ 1 / 2) ∧ (|u| < 1 / 2 → |X + u * c| < 1 / 2) := by
  have h1 := abs_add_le X (u * c)
  rw [abs_mul, hX] at h1
  have c0 := abs_nonneg c
  have l0 := abs_nonneg l
  constructor <;> intro hu
  · nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hl.le), mul_nonneg c0 (sub_nonneg.2 hu)]
  · rcases hc.eq_or_lt with h | h
    · rw [h] at h1; linarith
    · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hl), mul_nonneg c0 (sub_nonneg.2 hu.le)]

/-- A horizontal line close enough to the centre holds a segment of length 1 of the square. -/
theorem segment {p : ℝ × ℝ} {θ v : ℝ} (hv : 2 * |v - p.2| < reach θ) :
    ∃ g, ∀ u, (|u| ≤ 1 / 2 → (g + u, v) ∈ unitSquare p θ) ∧
      (|u| < 1 / 2 → (g + u, v) ∈ openSquare p θ) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  have hc := Real.abs_cos_le_one θ
  have hs := Real.abs_sin_le_one θ
  unfold reach at hv
  set c := Real.cos θ with hcdef
  set s := Real.sin θ with hsdef
  set z := v - p.2 with hz
  set D := |c| + |s| - 2 * |c| * |s| with hD
  have hD0 : 0 < D := lt_of_le_of_lt (by positivity) hv
  obtain ⟨σ, hσ, hσc⟩ := sign_of c
  obtain ⟨τ, hτ, hτs⟩ := sign_of s
  set l := 2 * z / D with hl
  have hl1 : |l| < 1 := by
    rw [hl, abs_div, abs_of_pos hD0, div_lt_one hD0, abs_mul, abs_two]; exact hv
  have hlD : l * D = 2 * z := div_mul_cancel₀ _ hD0.ne'
  set X := l * ((1 - |c|) / 2) * τ with hX
  set Y := l * ((1 - |s|) / 2) * σ with hY
  have aX : |X| = |l| * ((1 - |c|) / 2) := by
    rw [hX, abs_mul, abs_mul, hτ, abs_of_nonneg (by linarith : 0 ≤ (1 - |c|) / 2), mul_one]
  have aY : |Y| = |l| * ((1 - |s|) / 2) := by
    rw [hY, abs_mul, abs_mul, hσ, abs_of_nonneg (by linarith : 0 ≤ (1 - |s|) / 2), mul_one]
  have hXY : X * s + Y * c = z := by
    have : X * s + Y * c = l * ((1 - |c|) / 2) * (τ * s) + l * ((1 - |s|) / 2) * (σ * c) := by
      rw [hX, hY]; ring
    rw [this, hτs, hσc]
    rw [hD] at hlD
    linarith
  refine ⟨p.1 + (X * c - Y * s), fun u => ?_⟩
  have e1 : ucoord p θ (p.1 + (X * c - Y * s) + u, v) = X + u * c := by
    simp only [ucoord]
    rw [← hcdef, ← hsdef, ← hz, ← hXY]
    linear_combination X * hcs
  have e2 : vcoord p θ (p.1 + (X * c - Y * s) + u, v) = Y + -u * s := by
    simp only [vcoord]
    rw [← hcdef, ← hsdef, ← hz, ← hXY]
    linear_combination Y * hcs
  have m1 := mix (u := u) hc hl1 aX
  have m2 := mix (u := -u) hs hl1 aY
  rw [abs_neg] at m2
  constructor <;> intro hu <;> refine ⟨?_, ?_⟩
  · rw [e1]; exact m1.1 hu
  · rw [e2]; exact m2.1 hu
  · rw [e1]; exact m1.2 hu
  · rw [e2]; exact m2.2 hu

/-- A horizontal line comes that close to at most `m` centres when `L < m + 1`. -/
theorem line {n m : ℕ} {L v : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hL : L < m + 1) (T : Finset (Fin n)) (hv : ∀ i ∈ T, 2 * |v - (p i).2| < reach (θ i)) :
    T.card ≤ m := by
  classical
  have key : ∀ i, ∃ g, i ∈ T → ∀ u, (|u| ≤ 1 / 2 → (g + u, v) ∈ unitSquare (p i) (θ i)) ∧
      (|u| < 1 / 2 → (g + u, v) ∈ openSquare (p i) (θ i)) := fun i => by
    by_cases h : i ∈ T
    · obtain ⟨g, hg⟩ := segment (hv i h)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using key
  refine spaced hL T g (fun i hi => ?_) (fun i hi j hj hij => ?_)
  · obtain ⟨h1, -, -, -⟩ := P.inside i ((hg i hi (-(1 / 2))).1 (by rw [abs_neg, abs_of_pos]; norm_num))
    obtain ⟨-, h2, -, -⟩ := P.inside i ((hg i hi (1 / 2)).1 (by rw [abs_of_pos]; norm_num))
    dsimp only at h1 h2
    constructor <;> linarith
  · by_contra hcon
    have hab := abs_lt.1 (not_le.1 hcon)
    have h1 := (hg i hi ((g j - g i) / 2)).2 (by rw [abs_lt]; constructor <;> linarith)
    have h2 := (hg j hj ((g i - g j) / 2)).2 (by rw [abs_lt]; constructor <;> linarith)
    rw [show g i + (g j - g i) / 2 = g j + (g i - g j) / 2 by ring] at h1
    exact Set.disjoint_left.1 (P.disjoint i j hij) h1 h2

/-- Intervals of lengths `l` around `y`, at most `m` over any point. Among more than `m r` of them
there are `r + 1` in a chain. -/
theorem stack {ι : Type} [DecidableEq ι] {m : ℕ} {y l : ι → ℝ} (hl : ∀ i, 0 < l i)
    (hd : ∀ v, ∀ T : Finset ι, (∀ i ∈ T, 2 * |v - y i| < l i) → T.card ≤ m) :
    ∀ r (S : Finset ι), m * r < S.card → ∃ C ⊆ S, C.card = r + 1 ∧ ∃ f ∈ C, ∃ g ∈ C,
      (∀ i ∈ C, y f - l f / 2 ≤ y i - l i / 2) ∧
      ∑ i ∈ C, l i - l f / 2 - l g / 2 ≤ y g - y f := by
  intro r
  induction r with
  | zero =>
    intro S hS
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < S.card)
    exact ⟨{i}, by simpa using hi, by simp, i, by simp, i, by simp, by simp, by simp⟩
  | succ r ih =>
    intro S hS
    have hS0 : S.Nonempty := card_pos.1 (by omega)
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image (fun i => y i + l i / 2) hS0
    set e := y a + l a / 2 with he
    set T := S.filter fun j => y j - l j / 2 < e with hT
    -- a point just below `e` lies in all of `T`
    have hTm : T.card ≤ m := by
      have haT : a ∈ T := mem_filter.2 ⟨ha, by have := hl a; linarith⟩
      obtain ⟨b, hb, hmax⟩ := T.exists_max_image (fun j => y j - l j / 2) ⟨a, haT⟩
      have hb' := (mem_filter.1 hb).2
      refine hd ((y b - l b / 2 + e) / 2) T fun j hj => ?_
      have h1 := hmax j hj
      have h2 := hmin j (mem_filter.1 hj).1
      have : |(y b - l b / 2 + e) / 2 - y j| < l j / 2 := by rw [abs_lt]; constructor <;> linarith
      linarith
    have hcard : m * r < (S \ T).card := by
      have h : (S \ T).card + T.card = S.card :=
        card_sdiff_add_card_eq_card (filter_subset _ _)
      have : m * (r + 1) = m * r + m := by ring
      omega
    obtain ⟨C, hCS, hC, f, hf, g, hg, hfirst, hsum⟩ := ih _ hcard
    have hright : ∀ i ∈ C, e ≤ y i - l i / 2 := fun i hi => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 (hCS hi)
      by_contra h3
      exact h2 (mem_filter.2 ⟨h1, not_le.1 h3⟩)
    have haC : a ∉ C := fun h => by have := hright a h; have := hl a; linarith
    refine ⟨insert a C, insert_subset ha (hCS.trans sdiff_subset), by rw [card_insert_of_notMem haC, hC],
      a, mem_insert_self _ _, g, mem_insert_of_mem hg, fun i hi => ?_, ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · have := hright i hi; have := hl a; linarith
    · rw [sum_insert haC]
      have := hright f hf
      linarith

theorem one_le_width (θ : ℝ) : 1 ≤ |Real.cos θ| + |Real.sin θ| := by
  have h := Real.cos_sq_add_sin_sq θ
  rw [← sq_abs (Real.cos θ), ← sq_abs (Real.sin θ)] at h
  nlinarith [mul_nonneg (abs_nonneg (Real.cos θ)) (abs_nonneg (Real.sin θ)),
    add_nonneg (abs_nonneg (Real.cos θ)) (abs_nonneg (Real.sin θ))]

theorem reach_pos (θ : ℝ) : 0 < reach θ := by
  have h := Real.cos_sq_add_sin_sq θ
  rw [← sq_abs (Real.cos θ), ← sq_abs (Real.sin θ)] at h
  have h1 := one_le_width θ
  unfold reach
  nlinarith [sq_nonneg (|Real.cos θ| - |Real.sin θ|)]

/-- No centre is within 1/2 of the bottom or the top. -/
theorem centre_half {n : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (i : Fin n) : 1 / 2 ≤ (p i).2 ∧ (p i).2 ≤ L - 1 / 2 := by
  obtain ⟨z, -, h, -⟩ := exists_turn (θ i)
  have hw := one_le_width (θ i)
  rw [h] at hw
  obtain ⟨-, -, h1, h2⟩ := wall ((turn P fun _ => z).inside i)
  constructor <;> linarith

/-- **The main step.** If more than `m a` centres are no higher than that of `i`, and more than
`m b` are no lower than that of `j`, then `a + b` deficits bound how far `j` is above `i`. -/
theorem spread {n m a b : ℕ} {L D : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) (hL : L < m + 1)
    (hD : ∀ C : Finset (Fin n), C.card = a + b → ∑ x ∈ C, (1 - reach (θ x)) ≤ D) {i j : Fin n}
    (hi : m * a < (univ.filter fun x => (p x).2 ≤ (p i).2).card)
    (hj : m * b < (univ.filter fun x => (p j).2 ≤ (p x).2).card) (hij : (p i).2 < (p j).2) :
    (p j).2 - (p i).2 ≤ D - (a + b + 1 - L) := by
  have hl : ∀ x, 0 < reach (θ x) := fun x => reach_pos _
  obtain ⟨C, hC, cC, f, hf, g, hg, -, h1⟩ := stack (y := fun x => (p x).2) hl
    (fun v T hT => line P hL T hT) a _ hi
  obtain ⟨C', hC', cC', f', hf', g', hg', -, h2⟩ := stack (y := fun x => -(p x).2) hl
    (fun v T hT => line P hL (v := -v) T fun x hx => by
      rw [← abs_neg, show -(-v - (p x).2) = v - -(p x).2 by ring]; exact hT x hx) b _ hj
  have hgi := (mem_filter.1 (hC hg)).2
  have hgj := (mem_filter.1 (hC' hg')).2
  have hdis : Disjoint C C' := disjoint_left.2 fun x hx hx' => by
    have := (mem_filter.1 (hC hx)).2
    have := (mem_filter.1 (hC' hx')).2
    linarith
  have part : ∀ x ∈ C, ∀ x' ∈ C',
      ∑ x ∈ C, (1 - reach (θ x)) + ∑ x ∈ C', (1 - reach (θ x)) - (1 - reach (θ x)) -
        (1 - reach (θ x')) ≤ D := fun x hx x' hx' => by
    have hd : Disjoint (C.erase x) (C'.erase x') :=
      disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (erase_subset _ _) hdis)
    have h := hD (C.erase x ∪ C'.erase x') (by
      rw [card_union_of_disjoint hd, card_erase_of_mem hx, card_erase_of_mem hx', cC, cC']; omega)
    rw [sum_union hd, sum_erase_eq_sub hx, sum_erase_eq_sub hx'] at h
    linarith
  have q1 := part f hf f' hf'
  have q2 := part g hg g' hg'
  have w1 := (centre_half P f).1
  have w2 := (centre_half P f').2
  simp only [sum_sub_distrib, sum_const, cC, cC', nsmul_eq_mul, mul_one] at q1 q2
  push_cast at q1 q2
  linarith

/-- The same with the squares listed from the lowest centre to the highest, counted from 0. -/
theorem spread_sorted {n m a b : ℕ} {L D : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) (hL : L < m + 1) (hy : Monotone fun i => (p i).2)
    (hD : ∀ C : Finset (Fin n), C.card = a + b → ∑ x ∈ C, (1 - reach (θ x)) ≤ D) {i j : Fin n}
    (hi : m * a ≤ i) (hj : m * b + j < n) (hij : (p i).2 < (p j).2) :
    (p j).2 - (p i).2 ≤ D - (a + b + 1 - L) := by
  refine spread P hL hD ?_ ?_ hij
  · have : Iic i ⊆ univ.filter fun x => (p x).2 ≤ (p i).2 := fun x hx =>
      mem_filter.2 ⟨mem_univ _, hy (mem_Iic.1 hx)⟩
    have := card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · have : Ici j ⊆ univ.filter fun x => (p j).2 ≤ (p x).2 := fun x hx =>
      mem_filter.2 ⟨mem_univ _, hy (mem_Ici.1 hx)⟩
    have := card_le_card this
    rw [Fin.card_Ici] at this
    omega

/-- `m + 1` squares stand one above the other, so `m` deficits make up for `L < m + 1`. -/
theorem slack_le {n m : ℕ} {L D : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hL : L < m + 1) (hn : m * m < n)
    (hD : ∀ C : Finset (Fin n), C.card = m → ∑ x ∈ C, (1 - reach (θ x)) ≤ D) : m + 1 - L ≤ D := by
  obtain ⟨C, -, cC, f, hf, g, hg, -, h⟩ := stack (y := fun x => (p x).2)
    (fun x => reach_pos (θ x)) (fun v T hT => line P hL T hT) m univ (by simpa using hn)
  have q : ∀ x ∈ C, ∑ x ∈ C, (1 - reach (θ x)) - (1 - reach (θ x)) ≤ D := fun x hx => by
    have := hD (C.erase x) (by rw [card_erase_of_mem hx, cC]; rfl)
    rwa [sum_erase_eq_sub hx] at this
  have q1 := q f hf
  have q2 := q g hg
  have w1 := (centre_half P f).1
  have w2 := (centre_half P g).2
  simp only [sum_sub_distrib, sum_const, cC, nsmul_eq_mul, mul_one] at q1 q2
  push_cast at q1 q2
  linarith

/-- **How far the rows can bend.** Put `m (m + 1)` squares (`k² - k` with `k = m + 1`) in a square
of side `L < k`, listed by height. Two centres of one group of `m` differ by at most `D - (k - L)`,
where `D` bounds the sum of any `m` deficits. -/
theorem bend {m : ℕ} {L D : ℝ} {p : Fin (m * (m + 1)) → ℝ × ℝ} {θ : Fin (m * (m + 1)) → ℝ}
    (P : IsPacking (m * (m + 1)) L p θ) (hL : L < m + 1) (hy : Monotone fun i => (p i).2)
    (hD : ∀ C : Finset (Fin (m * (m + 1))), C.card = m → ∑ x ∈ C, (1 - reach (θ x)) ≤ D)
    {r : ℕ} {i j : Fin (m * (m + 1))} (hi : m * r ≤ i) (hj : (j : ℕ) < m * r + m) :
    (p j).2 - (p i).2 ≤ D - (m + 1 - L) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by have := i.2; simp [h] at this
  have hs := slack_le P hL (by nlinarith) hD
  rcases le_or_gt (p j).2 (p i).2 with hij | hij
  · linarith
  have hr : r ≤ m := Nat.lt_succ_iff.1 (lt_of_mul_lt_mul_left (hi.trans_lt i.2) (Nat.zero_le m))
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hr
  have hn : m * (m + 1) = m * b + (m * r + m) := by nth_rewrite 2 [hb]; ring
  have := spread_sorted (a := r) (b := b) P hL hy (by rwa [← hb]) hi (by omega) hij
  have e : (m : ℝ) = r + b := by exact_mod_cast hb
  rw [e]; exact this

/-- With one square fewer, the same bound holds for the lowest `m - 1` centres of each group. -/
theorem bend_short {m : ℕ} {L D : ℝ} {p : Fin (m * (m + 1) - 1) → ℝ × ℝ}
    {θ : Fin (m * (m + 1) - 1) → ℝ} (P : IsPacking (m * (m + 1) - 1) L p θ) (hL : L < m + 1)
    (hy : Monotone fun i => (p i).2)
    (hD : ∀ C : Finset (Fin (m * (m + 1) - 1)), C.card = m → ∑ x ∈ C, (1 - reach (θ x)) ≤ D)
    {r : ℕ} {i j : Fin (m * (m + 1) - 1)} (hi : m * r ≤ i) (hj : (j : ℕ) + 1 < m * r + m) :
    (p j).2 - (p i).2 ≤ D - (m + 1 - L) := by
  have h0 : m * r < m * (m + 1) := by have := i.2; omega
  have hr : r ≤ m := Nat.lt_succ_iff.1 (lt_of_mul_lt_mul_left h0 (Nat.zero_le m))
  have hm : 2 ≤ m := by
    by_contra h
    have := i.2
    interval_cases m <;> omega
  have hs := slack_le P hL (by have : m * (m + 1) = m * m + m := by ring
                               omega) hD
  rcases le_or_gt (p j).2 (p i).2 with hij | hij
  · linarith
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hr
  have hn : m * (m + 1) = m * b + (m * r + m) := by nth_rewrite 2 [hb]; ring
  have := spread_sorted (a := r) (b := b) P hL hy (by rwa [← hb]) hi (by omega) hij
  have e : (m : ℝ) = r + b := by exact_mod_cast hb
  rw [e]; exact this

/-- Every packing can be listed by height. -/
theorem exists_sorted {n : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ) :
    ∃ σ : Equiv.Perm (Fin n), IsPacking n L (p ∘ σ) (θ ∘ σ) ∧ Monotone fun i => ((p ∘ σ) i).2 :=
  ⟨Tuple.sort fun i => (p i).2, ⟨fun _ => P.inside _, fun _ _ h => P.disjoint _ _
    ((Tuple.sort fun i => (p i).2).injective.ne h)⟩, Tuple.monotone_sort fun i => (p i).2⟩

/-- Exchanging the two coordinates (`swap`) keeps the deficits, so everything above holds for
columns too. -/
theorem reach_neg (θ : ℝ) : reach (-θ) = reach θ := by
  unfold reach
  rw [Real.cos_neg, Real.sin_neg, abs_neg]

end

end Theory
