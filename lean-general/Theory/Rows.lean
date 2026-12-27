import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Theory.HolePairs

/-!
# Counting squares into rows and columns

`rows`: heights of `(m + 1) m` squares, at most `m` of them within any window of width `w`, fall
into `m + 1` levels of exactly `m`, each close to a half-integer.

`cells`: if the squares also have different cells, the empty cells are one in each row and column.
-/

namespace Theory

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- `q` windows of width `w` hold at most `m q` of the heights. -/
theorem windows {m : ℕ} {w : ℝ} (hw : 0 < w) (y : ι → ℝ)
    (hd : ∀ T : Finset ι, (∀ i ∈ T, ∀ j ∈ T, y i - y j < w) → T.card ≤ m) (a : ℝ) (q : ℕ)
    (T : Finset ι) (hT : ∀ i ∈ T, a ≤ y i ∧ y i < a + q * w) : T.card ≤ m * q := by
  have h := card_le_mul_card_image_of_maps_to (s := T) (t := range q)
    (f := fun i => ⌊(y i - a) / w⌋₊) (fun i hi => ?_) m (fun b _ => hd _ ?_)
  · simpa using h
  · obtain ⟨h1, h2⟩ := hT i hi
    rw [mem_range, Nat.floor_lt (div_nonneg (by linarith) hw.le), div_lt_iff₀ hw]
    linarith
  · intro i hi j hj
    simp only [mem_filter] at hi hj
    have hi1 := Nat.lt_floor_add_one ((y i - a) / w)
    have hj1 := Nat.floor_le (div_nonneg (sub_nonneg.2 (hT j hj.1).1) hw.le)
    rw [hi.2, div_lt_iff₀ hw] at hi1
    rw [hj.2, le_div_iff₀ hw] at hj1
    linarith

theorem rows {m : ℕ} {w L : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hs : ((m : ℝ) + 1) * (1 - w) < 1)
    (hL : L ≤ m + 1) (hcard : Fintype.card ι = (m + 1) * m) (y : ι → ℝ)
    (hy : ∀ i, 1 / 2 ≤ y i ∧ y i ≤ L - 1 / 2)
    (hd : ∀ T : Finset ι, (∀ i ∈ T, ∀ j ∈ T, y i - y j < w) → T.card ≤ m) :
    ∃ R : ι → ℕ, (∀ i, R i < m + 1) ∧ (∀ i, |y i - (R i + 1 / 2)| ≤ ((m : ℝ) + 1) * (1 - w)) ∧
      ∀ q < m + 1, (univ.filter fun i => R i = q).card = m := by
  have hn : ∀ i, 0 ≤ (y i - 1 / 2) / w := fun i => div_nonneg (by linarith [(hy i).1]) hw.le
  have f1 : ∀ i, (⌊(y i - 1 / 2) / w⌋₊ : ℝ) * w ≤ y i - 1 / 2 := fun i => by
    have := Nat.floor_le (hn i)
    rwa [le_div_iff₀ hw] at this
  have f2 : ∀ i, y i - 1 / 2 < ((⌊(y i - 1 / 2) / w⌋₊ : ℝ) + 1) * w := fun i => by
    have := Nat.lt_floor_add_one ((y i - 1 / 2) / w)
    rwa [div_lt_iff₀ hw] at this
  set R : ι → ℕ := fun i => ⌊(y i - 1 / 2) / w⌋₊ with hR
  have f3 : ∀ i, R i < m + 1 := fun i => by
    simp only [hR]
    rw [Nat.floor_lt (hn i), div_lt_iff₀ hw]
    push_cast
    linarith [(hy i).2]
  have f4 : ∀ q ∈ range (m + 1), (univ.filter fun i => R i = q).card ≤ m := fun q _ =>
    hd _ fun i hi j hj => by
      simp only [mem_filter, mem_univ, true_and] at hi hj
      have h1 := f2 i
      have h2 := f1 j
      change y i - 1 / 2 < ((R i : ℝ) + 1) * w at h1
      change (R j : ℝ) * w ≤ y j - 1 / 2 at h2
      rw [hi] at h1
      rw [hj] at h2
      linarith
  have f5 : ∑ q ∈ range (m + 1), (univ.filter fun i => R i = q).card = ∑ _q ∈ range (m + 1), m := by
    rw [← card_eq_sum_card_fiberwise (fun i _ => by simpa using f3 i)]
    simp [hcard]
  have f6 : ∀ q < m + 1, (univ.filter fun i => R i = q).card = m := fun q hq =>
    (sum_eq_sum_iff_of_le f4).1 f5 q (by simpa using hq)
  refine ⟨R, f3, fun i => ?_, f6⟩
  have hRm : (R i : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (f3 i)
  have hR0 : (0 : ℝ) ≤ R i := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have f7 : y i ≤ L - 1 / 2 - (m - R i) * w := by
    by_contra hcon
    rw [not_le] at hcon
    -- the squares in higher rows, and square `i`, are too many for the windows above
    have g1 : (univ.filter fun j => R i < R j).card = (m - R i) * m := by
      rw [card_eq_sum_card_fiberwise (f := R) (t := Ioc (R i) m)
        (fun j hj => by
          have := f3 j
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
          simp only [coe_Ioc, Set.mem_Ioc]
          omega)]
      rw [sum_congr rfl (g := fun _ => m)]
      · simp
      · intro q hq
        rw [mem_Ioc] at hq
        rw [← f6 q (by omega)]
        congr 1
        ext j
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨by omega, h⟩
    have g2 := windows (m := m) hw (fun j => -y j)
      (fun T hT => hd T fun a ha b hb => by have := hT b hb a ha; linarith)
      (1 / 2 - L) (m - R i) (insert i (univ.filter fun j => R i < R j)) (by
        intro j hj
        rw [Nat.cast_sub (Nat.lt_succ_iff.1 (f3 i))]
        refine ⟨by linarith [(hy j).2], ?_⟩
        rcases mem_insert.1 hj with rfl | hj
        · linarith
        · simp only [mem_filter, mem_univ, true_and] at hj
          have h1 : (R i : ℝ) + 1 ≤ R j := by exact_mod_cast hj
          have h2 := f1 j
          change (R j : ℝ) * w ≤ y j - 1 / 2 at h2
          have h3 := mul_le_mul_of_nonneg_right h1 hw.le
          linarith)
    rw [card_insert_of_notMem (by simp), g1, Nat.mul_comm] at g2
    omega
  have h1 := f1 i
  change (R i : ℝ) * w ≤ y i - 1 / 2 at h1
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

omit [DecidableEq ι] in
/-- Each column misses exactly one row. -/
theorem missing {m : ℕ} {C R : ι → ℕ} (hR : ∀ i, R i < m + 1)
    (hinj : ∀ i j, C i = C j → R i = R j → i = j)
    (hC : ∀ q < m + 1, (univ.filter fun i => C i = q).card = m) :
    ∃ h : ℕ → ℕ, ∀ c < m + 1, h c < m + 1 ∧ (∀ i, C i = c → R i ≠ h c) ∧
      ∀ r < m + 1, r ≠ h c → ∃ i, C i = c ∧ R i = r := by
  have key : ∀ c : ℕ, ∃ x : ℕ, c < m + 1 → x < m + 1 ∧ (∀ i, C i = c → R i ≠ x) ∧
      ∀ r < m + 1, r ≠ x → ∃ i, C i = c ∧ R i = r := by
    intro c
    by_cases hc : c < m + 1
    swap
    · exact ⟨0, fun h => absurd h hc⟩
    set I := (univ.filter fun i => C i = c).image R with hI
    have h1 : I.card = m := by
      rw [hI, card_image_of_injOn, hC c hc]
      intro i hi j hj hij
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
      exact hinj i j (hi.trans hj.symm) hij
    have h2 : I ⊆ range (m + 1) := by
      intro r hr
      obtain ⟨i, -, rfl⟩ := mem_image.1 hr
      simpa using hR i
    have h3 : (range (m + 1) \ I).card = 1 := by
      rw [card_sdiff_of_subset h2, h1, card_range]; omega
    obtain ⟨x, hx⟩ := card_eq_one.1 h3
    have h4 : ∀ r, r ∈ range (m + 1) \ I ↔ r = x := fun r => by rw [hx, mem_singleton]
    refine ⟨x, fun _ => ⟨?_, ?_, ?_⟩⟩
    · have := (h4 x).2 rfl
      simpa using (mem_sdiff.1 this).1
    · intro i hi hix
      have := (mem_sdiff.1 ((h4 x).2 rfl)).2
      exact this (mem_image.2 ⟨i, by simp [hi], hix⟩)
    · intro r hr hrx
      have : r ∈ I := by
        by_contra hn
        exact hrx ((h4 r).1 (mem_sdiff.2 ⟨by simpa using hr, hn⟩))
      obtain ⟨i, hi, h5⟩ := mem_image.1 this
      exact ⟨i, by simpa using hi, h5⟩
  choose h hh using key
  exact ⟨h, fun c hc => hh c hc⟩

omit [DecidableEq ι] in
/-- The empty cells form a pattern with one hole in each row and column. -/
theorem cells {m : ℕ} {C R : ι → ℕ} (hC : ∀ i, C i < m + 1) (hR : ∀ i, R i < m + 1)
    (hinj : ∀ i j, C i = C j → R i = R j → i = j)
    (hC' : ∀ q < m + 1, (univ.filter fun i => C i = q).card = m)
    (hR' : ∀ q < m + 1, (univ.filter fun i => R i = q).card = m) :
    ∃ h v : ℕ → ℕ, Holes (m + 1) h v ∧ (∀ i, C i ≠ v (R i)) ∧
      ∀ c < m + 1, ∀ r < m + 1, c ≠ v r → ∃ i, C i = c ∧ R i = r := by
  obtain ⟨h, hh⟩ := missing hR hinj hC'
  obtain ⟨v, hv⟩ := missing hC (fun i j a b => hinj i j b a) hR'
  refine ⟨h, v, ⟨fun c hc => ⟨(hh c hc).1, ?_⟩, fun r hr => ⟨(hv r hr).1, ?_⟩⟩,
    fun i => (hv (R i) (hR i)).2.1 i rfl, ?_⟩
  · by_contra hne
    obtain ⟨i, h1, h2⟩ := (hv (h c) (hh c hc).1).2.2 c hc (Ne.symm hne)
    exact (hh c hc).2.1 i h2 h1
  · by_contra hne
    obtain ⟨i, h1, h2⟩ := (hh (v r) (hv r hr).1).2.2 r hr (Ne.symm hne)
    exact (hv r hr).2.1 i h2 h1
  · intro c hc r hr hne
    obtain ⟨i, h1, h2⟩ := (hv r hr).2.2 c hc hne
    exact ⟨i, h2, h1⟩

end Theory
