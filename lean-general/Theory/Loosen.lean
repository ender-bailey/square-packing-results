import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Result 5, the count: how many holes loosen a grid

Cells of the `k` by `k` grid are pairs `(column, row)`, counted from 0, and `H` is the set of holes.
A pattern is loosening if every crossing of the filled cells climbs at least 2: from left to right by
steps right or up-right, and from bottom to top by steps up or up-left.

`loosening_holes`: such a pattern has at least `k + m` holes, where `k ≤ m² + m + 1`.
-/

namespace Theory

open Finset

/-- A crossing from left to right, in row `y c` at column `c`. -/
def Across (k : ℕ) (H : Finset (ℕ × ℕ)) (y : ℕ → ℕ) : Prop :=
  (∀ c < k, y c < k ∧ (c, y c) ∉ H) ∧ ∀ c, c + 1 < k → y (c + 1) = y c ∨ y (c + 1) = y c + 1

/-- A crossing from bottom to top, in column `x r` at row `r`. -/
def Upwards (k : ℕ) (H : Finset (ℕ × ℕ)) (x : ℕ → ℕ) : Prop :=
  (∀ r < k, x r < k ∧ (x r, r) ∉ H) ∧ ∀ r, r + 1 < k → x (r + 1) = x r ∨ x (r + 1) + 1 = x r

structure Loosening (k : ℕ) (H : Finset (ℕ × ℕ)) : Prop where
  inside : ∀ x ∈ H, x.1 < k ∧ x.2 < k
  across : ∀ y, Across k H y → y 0 + 2 ≤ y (k - 1)
  upwards : ∀ x, Upwards k H x → x (k - 1) + 2 ≤ x 0

/-- Each row has a hole, and some hole of the next row is not to the left of it. -/
structure Linked (k : ℕ) (H : Finset (ℕ × ℕ)) : Prop where
  inside : ∀ x ∈ H, x.2 < k
  hole : ∀ r < k, ∃ c, (c, r) ∈ H
  link : ∀ r, r + 1 < k → ∃ a b, (a, r) ∈ H ∧ (b, r + 1) ∈ H ∧ a ≤ b

/-- Holes read before `h`, with rows from the bottom up and each row from right to left. -/
def pos (H : Finset (ℕ × ℕ)) (h : ℕ × ℕ) : ℕ :=
  (H.filter fun x => x.2 < h.2 ∨ x.2 = h.2 ∧ h.1 < x.1).card

theorem pos_lt {H : Finset (ℕ × ℕ)} {x y : ℕ × ℕ} (hx : x ∈ H)
    (h : x.2 < y.2 ∨ x.2 = y.2 ∧ y.1 < x.1) : pos H x < pos H y := by
  refine card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
  · simp only [mem_filter] at hz ⊢
    exact ⟨hz.1, by omega⟩
  · have := hs (mem_filter.2 ⟨hx, h⟩)
    simp only [mem_filter] at this
    omega

theorem pos_rows {k : ℕ} {H : Finset (ℕ × ℕ)} (L : Linked k H) :
    ∀ d x y, x ∈ H → y ∈ H → x.2 + d = y.2 → 0 < d → pos H x + d ≤ pos H y := by
  intro d
  induction d with
  | zero => intro x y _ _ _ h; omega
  | succ d ih =>
    intro x y hx hy h _
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact pos_lt hx (by omega)
    · obtain ⟨c, hc⟩ := L.hole (x.2 + 1) (by have := L.inside y hy; omega)
      have h1 := pos_lt (y := (c, x.2 + 1)) hx (Or.inl (by simp))
      have h2 := ih _ y hc hy (by dsimp only; omega) hd
      omega

/-- Holes on one chain: the higher one is not to the left. -/
theorem chain_right {k : ℕ} {H : Finset (ℕ × ℕ)} (L : Linked k H) :
    ∀ d x y, x ∈ H → y ∈ H → x.2 + d = y.2 → 0 < d → pos H x + d = pos H y → x.1 ≤ y.1 := by
  intro d
  induction d with
  | zero => intro x y _ _ _ h; omega
  | succ d ih =>
    intro x y hx hy h _ hp
    obtain ⟨a, b, ha, hb, hab⟩ := L.link x.2 (by have := L.inside y hy; omega)
    have h1 : x.1 ≤ a := by
      by_contra hc
      have h2 := pos_lt (y := (a, x.2)) hx (Or.inr ⟨rfl, by simpa using hc⟩)
      have h3 := pos_rows L (d + 1) _ y ha hy h (by omega)
      omega
    have h4 := pos_lt (y := (b, x.2 + 1)) hx (Or.inl (by simp))
    refine h1.trans (hab.trans ?_)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · by_contra hc
      have h5 := pos_lt (y := y) hb (Or.inr ⟨by dsimp only; omega, by simpa using hc⟩)
      omega
    · have h5 := pos_rows L d _ y hb hy (by dsimp only; omega) hd
      exact ih _ y hb hy (by dsimp only; omega) hd (by omega)

theorem pos_ge {k : ℕ} {H : Finset (ℕ × ℕ)} (L : Linked k H) {x : ℕ × ℕ} (hx : x ∈ H) :
    x.2 ≤ pos H x := by
  rcases Nat.eq_zero_or_pos x.2 with h | h
  · omega
  · obtain ⟨c, hc⟩ := L.hole 0 (by have := L.inside x hx; omega)
    have := pos_rows L x.2 _ x hc hx (by simp) h
    omega

theorem pos_le {k : ℕ} {H : Finset (ℕ × ℕ)} (L : Linked k H) {x : ℕ × ℕ} (hx : x ∈ H) :
    pos H x + k ≤ H.card + x.2 := by
  have last : ∀ y ∈ H, pos H y < H.card := fun y hy => by
    refine card_lt_card ⟨filter_subset _ _, fun hs => ?_⟩
    have := hs hy
    simp only [mem_filter] at this
    omega
  have hk := L.inside x hx
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h | h
  · have := last x hx
    omega
  · obtain ⟨c, hc⟩ := L.hole (k - 1) (by omega)
    have h1 := pos_rows L (k - 1 - x.2) x _ hx hc (by dsimp only; omega) (by omega)
    have h2 := last _ hc
    omega

/-- A quarter turn of the pattern: rows become columns read from the right. -/
def turnCell (k : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.2, k - 1 - x.1)

/-- The number of the chain of a hole. -/
def chainNo (H : Finset (ℕ × ℕ)) (x : ℕ × ℕ) : ℕ := pos H x - x.2

theorem same_chain {k : ℕ} {H : Finset (ℕ × ℕ)} (L : Linked k H) {x y : ℕ × ℕ} (hx : x ∈ H)
    (hy : y ∈ H) (hne : x ≠ y) (h : chainNo H x = chainNo H y) :
    x.2 < y.2 ∧ x.1 ≤ y.1 ∨ y.2 < x.2 ∧ y.1 ≤ x.1 := by
  have h1 := pos_ge L hx
  have h2 := pos_ge L hy
  unfold chainNo at h
  rcases lt_trichotomy x.2 y.2 with hr | hr | hr
  · exact Or.inl ⟨hr, chain_right L (y.2 - x.2) x y hx hy (by omega) (by omega) (by omega)⟩
  · exfalso
    rcases lt_trichotomy x.1 y.1 with hc | hc | hc
    · have := pos_lt (H := H) (y := x) hy (Or.inr ⟨hr.symm, hc⟩); omega
    · exact hne (Prod.ext hc hr)
    · have := pos_lt (H := H) (y := y) hx (Or.inr ⟨hr, hc⟩); omega
  · exact Or.inr ⟨hr, chain_right L (x.2 - y.2) y x hy hx (by omega) (by omega) (by omega)⟩

/-- Chains in the two directions share at most one hole, which bounds the number of holes. -/
theorem holes_le_sq {k m : ℕ} {H : Finset (ℕ × ℕ)} (hin : ∀ x ∈ H, x.1 < k ∧ x.2 < k)
    (L : Linked k H) (L' : Linked k (H.image (turnCell k))) (hm : H.card = k + m) :
    k + m ≤ (m + 1) ^ 2 := by
  set H' := H.image (turnCell k) with hH'
  have hcard : H'.card ≤ k + m := hm ▸ card_image_le
  have h := card_le_card_of_injOn (s := H) (t := range (m + 1) ×ˢ range (m + 1))
    (fun x => (chainNo H x, chainNo H' (turnCell k x))) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · rw [card_product, card_range, hm, ← sq] at h
    exact h
  · have hx' : turnCell k x ∈ H' := mem_image_of_mem _ hx
    have h1 := pos_le L hx
    have h2 := pos_le L' hx'
    simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio, chainNo]
    omega
  · by_contra hne
    simp only [Prod.mk.injEq] at hxy
    have hx' : turnCell k x ∈ H' := mem_image_of_mem _ hx
    have hy' : turnCell k y ∈ H' := mem_image_of_mem _ hy
    have a1 := hin x hx
    have a2 := hin y hy
    have hne' : turnCell k x ≠ turnCell k y := fun h => hne (by
      simp only [turnCell, Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.1)
    have h1 := same_chain L hx hy hne hxy.1
    have h2 := same_chain L' hx' hy' hne' hxy.2
    simp only [turnCell] at h2
    omega

theorem Loosening.linked {k : ℕ} {H : Finset (ℕ × ℕ)} (P : Loosening k H) : Linked k H := by
  have hole : ∀ r < k, ∃ c, (c, r) ∈ H := fun r hr => by
    by_contra hn
    push Not at hn
    have := P.across (fun _ => r) ⟨fun c _ => ⟨hr, hn c⟩, fun _ _ => Or.inl rfl⟩
    omega
  refine ⟨fun x hx => (P.inside x hx).2, hole, fun r hr => ?_⟩
  by_contra hn
  push Not at hn
  -- change rows just after the last hole of the upper row
  obtain ⟨b0, hb0⟩ := hole (r + 1) hr
  obtain ⟨⟨b, r'⟩, hb, hmax⟩ := (H.filter fun x => x.2 = r + 1).exists_max_image (fun x => x.1)
    ⟨_, mem_filter.2 ⟨hb0, rfl⟩⟩
  obtain ⟨hb, rfl⟩ := mem_filter.1 hb
  have h := P.across (fun c => if c ≤ b then r else r + 1) ⟨fun c _ => ?_, fun c _ => ?_⟩
  · split at h <;> split at h <;> omega
  · beta_reduce
    split
    · exact ⟨by omega, fun hc => by have := hn c b hc hb; omega⟩
    · refine ⟨hr, fun hc => ?_⟩
      have := hmax _ (mem_filter.2 ⟨hc, rfl⟩)
      dsimp only at this
      omega
  · dsimp only
    split <;> split <;> omega

/-- A quarter turn exchanges the two kinds of crossing. -/
theorem Loosening.turn {k : ℕ} {H : Finset (ℕ × ℕ)} (P : Loosening k H) :
    Linked k (H.image (turnCell k)) := by
  have mem : ∀ c r, c < k → ((r, k - 1 - c) ∈ H.image (turnCell k) ↔ (c, r) ∈ H) := by
    intro c r hc
    simp only [mem_image, turnCell, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, h1, h2, h3⟩
      have := (P.inside _ h1).1
      dsimp only at this h2 h3
      obtain rfl : a = c := by omega
      exact h2 ▸ h1
    · exact fun h => ⟨_, h, rfl, rfl⟩
  have hole : ∀ c < k, ∃ r, (c, r) ∈ H := fun c hc => by
    by_contra hn
    push Not at hn
    have := P.upwards (fun _ => c) ⟨fun r _ => ⟨hc, hn r⟩, fun _ _ => Or.inl rfl⟩
    omega
  refine ⟨fun x hx => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have := (P.inside y hy).1
    simp only [turnCell]; omega
  · obtain ⟨a, ha⟩ := hole (k - 1 - r) (by omega)
    refine ⟨a, ?_⟩
    have := (mem _ a (by omega)).2 ha
    rwa [show k - 1 - (k - 1 - r) = r by omega] at this
  · -- columns `c + 1` and `c`
    obtain ⟨c, hc⟩ : ∃ c, c + 1 + r = k - 1 := ⟨k - 1 - r - 1, by omega⟩
    by_contra hn
    push Not at hn
    have hn' : ∀ a b, (c + 1, a) ∈ H → (c, b) ∈ H → b < a := fun a b ha hb => by
      have h1 := (mem _ a (by omega)).2 ha
      have h2 := (mem _ b (by omega)).2 hb
      rw [show k - 1 - (c + 1) = r by omega] at h1
      rw [show k - 1 - c = r + 1 by omega] at h2
      exact hn a b h1 h2
    obtain ⟨b0, hb0⟩ := hole c (by omega)
    obtain ⟨⟨c', b⟩, hb, hmax⟩ := (H.filter fun x => x.1 = c).exists_max_image (fun x => x.2)
      ⟨_, mem_filter.2 ⟨hb0, rfl⟩⟩
    obtain ⟨hb', rfl⟩ := mem_filter.1 hb
    dsimp only at hn' hc hmax hb'
    have h := P.upwards (fun r => if r ≤ b then c' + 1 else c') ⟨fun a _ => ?_, fun a _ => ?_⟩
    · split at h <;> split at h <;> omega
    · beta_reduce
      split
      · exact ⟨by omega, fun ha => by have := hn' a b ha hb'; omega⟩
      · refine ⟨by omega, fun ha => ?_⟩
        have := hmax _ (mem_filter.2 ⟨ha, rfl⟩)
        dsimp only at this
        omega
    · dsimp only
      split <;> split <;> omega

/-- **Result 5, lower bound.** A loosening pattern has `k + m` holes for some `m` with
`k ≤ m² + m + 1`. -/
theorem loosening_holes {k : ℕ} {H : Finset (ℕ × ℕ)} (P : Loosening k H) :
    ∃ m, H.card = k + m ∧ k ≤ m ^ 2 + m + 1 := by
  have hk : k ≤ H.card := by
    have h := card_le_card_of_surjOn (s := H) (t := range k) (fun x => x.2) (fun r hr => by
      obtain ⟨c, hc⟩ := P.linked.hole r (by simpa using hr)
      exact ⟨_, hc, rfl⟩)
    simpa using h
  refine ⟨H.card - k, by omega, ?_⟩
  have := holes_le_sq P.inside P.linked P.turn (show H.card = k + (H.card - k) by omega)
  nlinarith

end Theory
