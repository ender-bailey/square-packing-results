import Theory.Turned
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Result 5, the construction: patterns with the least number of holes

For `k = m² + m + 1` the holes are the cells `(c, r)` with `c - m r = q` modulo `m² + 1`, for a
suitable `q`. For smaller `k` a row and a column with one hole between them are deleted, one pair at
a time. Sizes 2, 4, 5 and 8 have their own patterns.

`least_holes`: for every `k ≥ 2` the smallest loosening pattern has `k + m` holes, where `m` is the
least number with `k ≤ m² + m + 1`.
-/

namespace Theory

open Finset

/-- The two kinds of link between holes that make a pattern loosening. -/
structure Good (k : ℕ) (H : Finset (ℕ × ℕ)) : Prop where
  inside : ∀ x ∈ H, x.1 < k ∧ x.2 < k
  row : ∀ r < k, ∃ x ∈ H, x.2 = r
  col : ∀ c < k, ∃ x ∈ H, x.1 = c
  rows : ∀ r < k - 1, ∃ x ∈ H, ∃ y ∈ H, x.2 = r ∧ y.2 = r + 1 ∧ x.1 ≤ y.1
  cols : ∀ c < k - 1, ∃ x ∈ H, ∃ y ∈ H, x.1 = c + 1 ∧ y.1 = c ∧ x.2 ≤ y.2

/-- A sequence that never goes down and rises by less than 2 changes at most once. -/
theorem one_step {k : ℕ} {y : ℕ → ℕ} (hs : ∀ c, c + 1 < k → y (c + 1) = y c ∨ y (c + 1) = y c + 1)
    (h : y (k - 1) < y 0 + 2) (hk : 0 < k) :
    (∀ c < k, y c = y 0) ∨ ∃ t, t + 1 < k ∧ (∀ c ≤ t, y c = y 0) ∧
      ∀ c, t < c → c < k → y c = y 0 + 1 := by
  have mono : ∀ d c, c + d < k → y c ≤ y (c + d) := by
    intro d
    induction d with
    | zero => intro c _; exact le_rfl
    | succ d ih =>
      intro c hc
      have h1 := ih c (by omega)
      have h2 := hs (c + d) (by omega)
      rw [← Nat.add_assoc]
      omega
  by_cases hall : ∀ c < k, y c = y 0
  · exact Or.inl hall
  · right
    push Not at hall
    classical
    have hex : ∃ c, c < k ∧ y c ≠ y 0 := by
      obtain ⟨c, h1, h2⟩ := hall; exact ⟨c, h1, h2⟩
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    have hmin := fun c => Nat.find_min hex (m := c)
    set t := Nat.find hex
    have ht : t ≠ 0 := fun h0 => h2 (by rw [h0])
    refine ⟨t - 1, by omega, fun c hc => ?_, fun c hc hck => ?_⟩
    · by_contra hne
      exact hmin c (by omega) ⟨by omega, hne⟩
    · have a1 := mono t 0 (by omega)
      have a2 := mono (c - t) t (by omega)
      have a3 := mono (k - 1 - c) c (by omega)
      rw [Nat.zero_add] at a1
      rw [show t + (c - t) = c by omega] at a2
      rw [show c + (k - 1 - c) = k - 1 by omega] at a3
      omega

theorem Good.loosening {k : ℕ} (hk : 0 < k) {H : Finset (ℕ × ℕ)} (G : Good k H) :
    Loosening k H := by
  refine ⟨G.inside, fun y hy => ?_, fun x hx => ?_⟩
  · by_contra hc
    rcases one_step hy.2 (by omega) hk with h | ⟨t, ht, h1, h2⟩
    · obtain ⟨z, hz, hz'⟩ := G.row (y 0) (hy.1 0 hk).1
      have a := (G.inside z hz).1
      refine (hy.1 z.1 a).2 ?_
      rw [h z.1 a, ← hz']; exact hz
    · have b := (hy.1 (t + 1) ht).1
      rw [h2 (t + 1) (by omega) ht] at b
      obtain ⟨z, hz, w, hw, e1, e2, e3⟩ := G.rows (y 0) (by omega)
      have a1 := (G.inside z hz).1
      have a2 := (G.inside w hw).1
      have c1 : t < z.1 := by
        by_contra hh
        refine (hy.1 z.1 a1).2 ?_
        rw [h1 z.1 (by omega), ← e1]; exact hz
      refine (hy.1 w.1 a2).2 ?_
      rw [h2 w.1 (by omega) a2, ← e2]; exact hw
  · by_contra hc
    -- read the columns from the right
    have hx1 : ∀ r < k, x r < k := fun r hr => (hx.1 r hr).1
    have e0 := hx1 0 hk
    have ek := hx1 (k - 1) (by omega)
    rcases one_step (k := k) (y := fun r => k - x r) (fun r hr => by
        have a1 := hx1 r (by omega)
        have a2 := hx1 (r + 1) hr
        have := hx.2 r hr
        omega) (by omega) hk with h | ⟨t, ht, h1, h2⟩
    · obtain ⟨z, hz, hz'⟩ := G.col (x 0) e0
      have a := (G.inside z hz).2
      refine (hx.1 z.2 a).2 ?_
      have := h z.2 a
      have := hx1 z.2 a
      rw [show x z.2 = z.1 by omega]; exact hz
    · have b1 := h2 (t + 1) (by omega) ht
      have b2 := hx1 (t + 1) ht
      have b3 := h1 t le_rfl
      obtain ⟨z, hz, w, hw, e1, e2, e3⟩ := G.cols (x 0 - 1) (by omega)
      have a1 := (G.inside z hz).2
      have a2 := (G.inside w hw).2
      have c1 : t < z.2 := by
        by_contra hh
        refine (hx.1 z.2 a1).2 ?_
        have := h1 z.2 (by omega)
        have := hx1 z.2 a1
        rw [show x z.2 = z.1 by omega]; exact hz
      refine (hx.1 w.2 a2).2 ?_
      have := h2 w.2 (by omega) a2
      have := hx1 w.2 a2
      rw [show x w.2 = w.1 by omega]; exact hw

/-! ### The lattice pattern -/

/-- Cells `(c, r)` of the `k` by `k` grid with `c - m r = q` modulo `m² + 1`. -/
def lattice (m k q : ℕ) : Finset (ℕ × ℕ) :=
  (range k ×ˢ range k).filter fun x => ((m ^ 2 + 1 : ℕ) : ℤ) ∣ (x.1 : ℤ) - m * x.2 - q

theorem mem_lattice {m k q : ℕ} {x : ℕ × ℕ} : x ∈ lattice m k q ↔
    (x.1 < k ∧ x.2 < k) ∧ ((m ^ 2 + 1 : ℕ) : ℤ) ∣ (x.1 : ℤ) - m * x.2 - q := by
  simp [lattice]

/-- The representative of `z` in `0, …, m²`. -/
theorem rep (m : ℕ) (z : ℤ) : ∃ a : ℕ, a ≤ m ^ 2 ∧ ((m ^ 2 + 1 : ℕ) : ℤ) ∣ (a : ℤ) - z := by
  have hN : (0 : ℤ) < ((m ^ 2 + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos _
  have h1 := Int.emod_nonneg z hN.ne'
  have h2 := Int.emod_lt_of_pos z hN
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h1
  refine ⟨a, ?_, ?_⟩
  · rw [ha] at h2
    have : a < m ^ 2 + 1 := by exact_mod_cast h2
    omega
  · rw [← ha]
    exact ⟨-(z / ((m ^ 2 + 1 : ℕ) : ℤ)), by
      have := Int.emod_add_mul_ediv z ((m ^ 2 + 1 : ℕ) : ℤ)
      linear_combination this⟩

theorem lattice_good (m q : ℕ) : Good (m ^ 2 + m + 1) (lattice m (m ^ 2 + m + 1) q) := by
  have hN : ((m ^ 2 + 1 : ℕ) : ℤ) = (m : ℤ) ^ 2 + 1 := by push_cast; rfl
  have R : ∀ r : ℕ, ∃ a : ℕ, a ≤ m ^ 2 ∧ ((m ^ 2 + 1 : ℕ) : ℤ) ∣ (a : ℤ) - m * r - q := fun r => by
    obtain ⟨a, h1, h2⟩ := rep m (m * r + q)
    exact ⟨a, h1, by rw [sub_sub]; exact h2⟩
  have C : ∀ c : ℕ, ∃ b : ℕ, b ≤ m ^ 2 ∧ ((m ^ 2 + 1 : ℕ) : ℤ) ∣ (c : ℤ) - m * b - q := fun c => by
    obtain ⟨b, h1, d, h2⟩ := rep m (m * (q - c))
    refine ⟨b, h1, c - q - m * d, ?_⟩
    rw [hN] at h2 ⊢
    linear_combination (-(m : ℤ)) * h2
  refine ⟨fun x hx => (mem_lattice.1 hx).1, fun r hr => ?_, fun c hc => ?_, fun r hr => ?_,
    fun c hc => ?_⟩
  · obtain ⟨a, h1, h2⟩ := R r
    exact ⟨(a, r), mem_lattice.2 ⟨⟨by dsimp only; omega, hr⟩, h2⟩, rfl⟩
  · obtain ⟨b, h1, h2⟩ := C c
    exact ⟨(c, b), mem_lattice.2 ⟨⟨hc, by dsimp only; omega⟩, h2⟩, rfl⟩
  · obtain ⟨a, h1, h2⟩ := R r
    refine ⟨(a, r), mem_lattice.2 ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, h2⟩, (a + m, r + 1),
      mem_lattice.2 ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩, rfl, rfl, by simp⟩
    have e : ((a + m : ℕ) : ℤ) - m * ((r + 1 : ℕ) : ℤ) - q = (a : ℤ) - m * r - q := by
      push_cast; ring
    dsimp only
    rw [e]; exact h2
  · obtain ⟨b, h1, h2⟩ := C (c + 1)
    refine ⟨(c + 1, b), mem_lattice.2 ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, h2⟩, (c, b + m),
      mem_lattice.2 ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩, rfl, rfl, by simp⟩
    have e : (c : ℤ) - m * ((b + m : ℕ) : ℤ) - q =
        (((c + 1 : ℕ) : ℤ) - m * b - q) - ((m ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast; ring
    dsimp only
    rw [e]; exact dvd_sub_self_right.2 h2

/-- Some shift `q` gives at most `k + m` holes. -/
theorem exists_lattice (m : ℕ) :
    ∃ q, (lattice m (m ^ 2 + m + 1) q).card ≤ m ^ 2 + m + 1 + m := by
  by_contra hc
  push Not at hc
  set k := m ^ 2 + m + 1 with hk
  have h1 : k * k ≥ ∑ q ∈ range (m ^ 2 + 1), (lattice m k q).card := by
    rw [← card_biUnion]
    · calc _ ≤ (range k ×ˢ range k).card := card_le_card fun x hx => by
            obtain ⟨q, -, hq⟩ := mem_biUnion.1 hx
            exact (mem_filter.1 hq).1
        _ = k * k := by rw [card_product, card_range]
    · intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro x hxa hxb
      have d1 := (mem_lattice.1 hxa).2
      have d2 := (mem_lattice.1 hxb).2
      have d3 := dvd_sub d2 d1
      rw [show (x.1 : ℤ) - m * x.2 - b - ((x.1 : ℤ) - m * x.2 - a) = a - b by ring] at d3
      simp only [coe_range, Set.mem_Iio] at ha hb
      apply hab
      have := Int.eq_zero_of_abs_lt_dvd d3 (by rw [abs_lt]; constructor <;> omega)
      omega
  have h2 := card_nsmul_le_sum (range (m ^ 2 + 1)) (fun q => (lattice m k q).card) (k + m + 1)
    fun q _ => hc q
  rw [card_range, smul_eq_mul] at h2
  have h3 := h2.trans h1
  have e : (m ^ 2 + 1) * (k + m + 1) = k * k + 1 := by rw [hk]; ring
  omega

/-! ### Deleting a row and a column -/

/-- If every value below `k` is taken, at least `2 k - |H|` elements are alone at their value. -/
theorem alone {α : Type} [DecidableEq α] (H : Finset α) (g : α → ℕ) (k : ℕ) (hg : ∀ x ∈ H, g x < k)
    (hs : ∀ r < k, ∃ x ∈ H, g x = r) :
    2 * k ≤ H.card + (H.filter fun x => ∀ y ∈ H, g y = g x → y = x).card := by
  classical
  set A := H.filter fun x => ∀ y ∈ H, g y = g x → y = x with hA
  have h1 : H.card = ∑ r ∈ range k, (H.filter fun x => g x = r).card :=
    card_eq_sum_card_fiberwise fun x hx => by simpa using hg x hx
  have h2 : A.card = ∑ r ∈ range k, (A.filter fun x => g x = r).card :=
    card_eq_sum_card_fiberwise fun x hx => by simpa using hg x (mem_filter.1 hx).1
  rw [h1, h2, ← sum_add_distrib]
  have h3 := card_nsmul_le_sum (range k)
    (fun r => (H.filter fun x => g x = r).card + (A.filter fun x => g x = r).card) 2 (fun r hr => ?_)
  · rw [card_range, smul_eq_mul] at h3
    omega
  · obtain ⟨x, hx, hxr⟩ := hs r (by simpa using hr)
    have p1 : 0 < (H.filter fun x => g x = r).card := card_pos.2 ⟨x, mem_filter.2 ⟨hx, hxr⟩⟩
    by_cases h : (H.filter fun x => g x = r).card = 1
    · have : 0 < (A.filter fun x => g x = r).card := by
        refine card_pos.2 ⟨x, mem_filter.2 ⟨mem_filter.2 ⟨hx, fun y hy hyx => ?_⟩, hxr⟩⟩
        exact card_le_one.1 h.le y (mem_filter.2 ⟨hy, hyx.trans hxr⟩) x (mem_filter.2 ⟨hx, hxr⟩)
      omega
    · omega

/-- The place of `x` once `t` is taken out. -/
def close (t x : ℕ) : ℕ := if x < t then x else x - 1

theorem Good.delete {k m : ℕ} {H : Finset (ℕ × ℕ)} (G : Good (k + 1) H) (hk : 3 * m ≤ k)
    (hc : H.card ≤ k + 1 + m) : ∃ H', Good k H' ∧ H'.card ≤ k + m := by
  classical
  have a1 := alone H (fun x => x.2) (k + 1) (fun x hx => (G.inside x hx).2) G.row
  have a2 := alone H (fun x => x.1) (k + 1) (fun x hx => (G.inside x hx).1) G.col
  set A := H.filter fun x => ∀ y ∈ H, y.2 = x.2 → y = x
  set B := H.filter fun x => ∀ y ∈ H, y.1 = x.1 → y = x
  have a3 := card_union_add_card_inter A B
  have a4 : (A ∪ B).card ≤ H.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have a5 : 0 < (A ∩ B).card := by omega
  obtain ⟨⟨c, r⟩, hz⟩ := card_pos.1 a5
  obtain ⟨hzA, hzB⟩ := mem_inter.1 hz
  obtain ⟨hH, hr⟩ := mem_filter.1 hzA
  have hcl := (mem_filter.1 hzB).2
  dsimp only at hr hcl
  -- the other holes avoid row `r` and column `c`
  have nr : ∀ x ∈ H, x.2 = r → x.1 = c := fun x hx h => by rw [hr x hx h]
  have nc : ∀ x ∈ H, x.1 = c → x.2 = r := fun x hx h => by rw [hcl x hx h]
  have hcr := G.inside _ hH
  dsimp only at hcr
  let f : ℕ × ℕ → ℕ × ℕ := fun x => (close c x.1, close r x.2)
  have hf : ∀ x ∈ H, x.2 ≠ r → f x ∈ (H.erase (c, r)).image f := fun x hx h =>
    mem_image_of_mem _ (mem_erase.2 ⟨fun e => h (by rw [e]), hx⟩)
  have hf' : ∀ x ∈ H, x.1 ≠ c → f x ∈ (H.erase (c, r)).image f := fun x hx h =>
    mem_image_of_mem _ (mem_erase.2 ⟨fun e => h (by rw [e]), hx⟩)
  refine ⟨(H.erase (c, r)).image f, ⟨fun x hx => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨hne, hy⟩ := mem_erase.1 hy
    have b1 := G.inside y hy
    have b2 : y.2 ≠ r := fun h => hne (hr y hy h)
    have b3 : y.1 ≠ c := fun h => hne (hcl y hy h)
    simp only [f, close]
    constructor <;> split <;> omega
  · by_cases h : s < r
    · obtain ⟨x, hx, e⟩ := G.row s (by omega)
      exact ⟨f x, hf x hx (by omega), by simp only [f, close]; split <;> omega⟩
    · obtain ⟨x, hx, e⟩ := G.row (s + 1) (by omega)
      exact ⟨f x, hf x hx (by omega), by simp only [f, close]; split <;> omega⟩
  · by_cases h : s < c
    · obtain ⟨x, hx, e⟩ := G.col s (by omega)
      exact ⟨f x, hf' x hx (by omega), by simp only [f, close]; split <;> omega⟩
    · obtain ⟨x, hx, e⟩ := G.col (s + 1) (by omega)
      exact ⟨f x, hf' x hx (by omega), by simp only [f, close]; split <;> omega⟩
  · rcases lt_trichotomy (s + 1) r with h | h | h
    · obtain ⟨x, hx, y, hy, e1, e2, e3⟩ := G.rows s (by omega)
      refine ⟨f x, hf x hx (by omega), f y, hf y hy (by omega), ?_, ?_, ?_⟩ <;>
        simp only [f, close] <;> split <;> (try split) <;> omega
    · obtain ⟨x, hx, y, hy, e1, e2, e3⟩ := G.rows s (by omega)
      obtain ⟨x', hx', y', hy', e1', e2', e3'⟩ := G.rows (s + 1) (by omega)
      have b1 := nr y hy (by omega)
      have b2 := nr x' hx' (by omega)
      refine ⟨f x, hf x hx (by omega), f y', hf y' hy' (by omega), ?_, ?_, ?_⟩ <;>
        simp only [f, close] <;> split <;> (try split) <;> omega
    · obtain ⟨x, hx, y, hy, e1, e2, e3⟩ := G.rows (s + 1) (by omega)
      refine ⟨f x, hf x hx (by omega), f y, hf y hy (by omega), ?_, ?_, ?_⟩ <;>
        simp only [f, close] <;> split <;> (try split) <;> omega
  · rcases lt_trichotomy (s + 1) c with h | h | h
    · obtain ⟨x, hx, y, hy, e1, e2, e3⟩ := G.cols s (by omega)
      refine ⟨f x, hf' x hx (by omega), f y, hf' y hy (by omega), ?_, ?_, ?_⟩ <;>
        simp only [f, close] <;> split <;> (try split) <;> omega
    · obtain ⟨x, hx, y, hy, e1, e2, e3⟩ := G.cols s (by omega)
      obtain ⟨x', hx', y', hy', e1', e2', e3'⟩ := G.cols (s + 1) (by omega)
      have b1 := nc x hx (by omega)
      have b2 := nc y' hy' (by omega)
      refine ⟨f x', hf' x' hx' (by omega), f y, hf' y hy (by omega), ?_, ?_, ?_⟩ <;>
        simp only [f, close] <;> split <;> (try split) <;> omega
    · obtain ⟨x, hx, y, hy, e1, e2, e3⟩ := G.cols (s + 1) (by omega)
      refine ⟨f x, hf' x hx (by omega), f y, hf' y hy (by omega), ?_, ?_, ?_⟩ <;>
        simp only [f, close] <;> split <;> (try split) <;> omega
  · have h1 : ((H.erase (c, r)).image f).card ≤ (H.erase (c, r)).card := card_image_le
    rw [card_erase_of_mem hH] at h1
    omega

theorem exists_good {k m : ℕ} (h1 : k ≤ m ^ 2 + m + 1) (h2 : 3 * m ≤ k) :
    ∃ H, Good k H ∧ H.card ≤ k + m := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
  induction d generalizing k with
  | zero =>
    obtain ⟨q, hq⟩ := exists_lattice m
    obtain rfl : k = m ^ 2 + m + 1 := by omega
    exact ⟨_, lattice_good m q, hq⟩
  | succ d ih =>
    obtain ⟨H, G, hH⟩ := ih (k := k + 1) (by omega) (by omega) (by omega)
    exact G.delete h2 hH

instance (k : ℕ) (H : Finset (ℕ × ℕ)) : Decidable (Good k H) :=
  decidable_of_iff ((∀ x ∈ H, x.1 < k ∧ x.2 < k) ∧ (∀ r < k, ∃ x ∈ H, x.2 = r) ∧
    (∀ c < k, ∃ x ∈ H, x.1 = c) ∧
    (∀ r < k - 1, ∃ x ∈ H, ∃ y ∈ H, x.2 = r ∧ y.2 = r + 1 ∧ x.1 ≤ y.1) ∧
    ∀ c < k - 1, ∃ x ∈ H, ∃ y ∈ H, x.1 = c + 1 ∧ y.1 = c ∧ x.2 ≤ y.2)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- **Result 5, Theorem B.** For `k ≥ 2` and the least `m` with `k ≤ m² + m + 1`, some loosening
pattern has `k + m` holes, and none has fewer. -/
theorem least_holes {k m : ℕ} (hk : 2 ≤ k) (h1 : k ≤ m ^ 2 + m + 1)
    (h2 : ∀ l < m, l ^ 2 + l + 1 < k) :
    (∃ H, Loosening k H ∧ H.card = k + m) ∧ ∀ H, Loosening k H → k + m ≤ H.card := by
  have low : ∀ H, Loosening k H → k + m ≤ H.card := fun H P => by
    obtain ⟨l, h3, h4⟩ := loosening_holes P
    by_contra h5
    have := h2 l (by omega)
    omega
  refine ⟨?_, low⟩
  have good : ∃ H, Good k H ∧ H.card ≤ k + m := by
    by_cases h3 : 3 * m ≤ k
    · exact exists_good h1 h3
    · have hm : m ≤ 3 := by
        by_contra h4
        obtain ⟨l, rfl⟩ : ∃ l, m = l + 4 := ⟨m - 4, by omega⟩
        have := h2 (l + 3) (by omega)
        nlinarith
      interval_cases m
      · omega
      · obtain rfl : k = 2 := by omega
        exact ⟨{(0, 0), (1, 0), (0, 1)}, by decide, by decide⟩
      · have := h2 1 (by omega)
        obtain rfl | rfl : k = 4 ∨ k = 5 := by omega
        · exact ⟨{(2, 0), (1, 1), (3, 1), (0, 2), (2, 2), (0, 3)}, by decide, by decide⟩
        · exact ⟨{(2, 0), (1, 1), (4, 1), (3, 2), (0, 3), (3, 3), (2, 4)}, by decide, by decide⟩
      · have := h2 2 (by omega)
        obtain rfl : k = 8 := by omega
        exact ⟨{(3, 0), (5, 1), (0, 2), (7, 2), (2, 3), (4, 4), (0, 5), (1, 5), (6, 5), (3, 6),
          (5, 7)}, by decide, by decide⟩
  obtain ⟨H, G, hH⟩ := good
  have P := G.loosening (by omega)
  exact ⟨H, P, le_antisymm hH (low H P)⟩

/-- For every `k ≥ 2`, `k² - k - m` squares fit in a side below `k`, namely
`k - θ + (k + 3) θ²` with every square turned by `θ`. -/
theorem beats_grid {k m : ℕ} (hk : 2 ≤ k) (h1 : k ≤ m ^ 2 + m + 1) (h2 : ∀ l < m, l ^ 2 + l + 1 < k)
    {θ : ℝ} (h3 : 0 < θ) (h4 : 4 * ((k : ℝ) + 1) * θ ≤ 1) :
    Sq26.Packs (k ^ 2 - (k + m)) (k - θ + (k + 3) * θ ^ 2) := by
  obtain ⟨H, P, hH⟩ := (least_holes hk h1 h2).1
  exact hH ▸ loosened (by omega) P h3 h4

end Theory
