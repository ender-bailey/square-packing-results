import Theory.Middle
import Theory.Bend

/-!
# Pushing the upright squares onto grid cells

The tilted squares stay where they are. The
upright ones move only across, to a whole distance from the left or the right wall, except for those
between two tilted squares. The same holds upwards. If every upright square lands on such a place in
both directions, they fill different cells of a `k` by `k` grid, and the hole that is left has `k`
cells more than there are tilted squares.

Nothing is used about the tilted squares except that they are convex and stay fixed. So the results are
proved for a `Room` with any convex obstacles. This also covers small tilts: squares of small tilt can be
counted as upright, a little smaller.
-/

namespace Theory

open Sq26 Finset

/-! ## The push without geometry -/

/-- `Steps R n i j`: `n` steps of `R` lead from `i` to `j`. -/
inductive Steps {ι : Type} (R : ι → ι → Prop) : ℕ → ι → ι → Prop
  | refl (i) : Steps R 0 i i
  | tail {n i j k} : Steps R n i j → R j k → Steps R (n + 1) i k

theorem Steps.chain {ι : Type} {R : ι → ι → Prop} {n : ℕ} {i j : ι} (h : Steps R n i j) :
    Relation.ReflTransGen R i j := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h

/-- Everything pushed down as far as it goes: each place is a lower bound plus whole steps. -/
theorem push_down {ι : Type} [Finite ι] {R : ι → ι → Prop} {x l : ι → ℝ} (hl : ∀ i, l i ≤ x i)
    (hx : ∀ i j, R i j → x i + 1 ≤ x j) : ∃ a : ι → ℝ, (∀ i, l i ≤ a i) ∧ (∀ i, a i ≤ x i) ∧
      (∀ i j, R i j → a i + 1 ≤ a j) ∧ ∀ i, ∃ n j, Steps R n j i ∧ a i = l j + (n : ℕ) := by
  have h1 : ∀ n i j, Steps R n i j → l i + (n : ℕ) ≤ x j := fun n i j h => by
    induction h with
    | refl => simpa using hl _
    | tail _ h ih => have := hx _ _ h; push_cast; linarith
  have h2 : ∀ i, ∃ c : ℕ × ι, Steps R c.1 c.2 i ∧
      ∀ d : ℕ × ι, Steps R d.1 d.2 i → l d.2 + d.1 ≤ l c.2 + c.1 := fun i => by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ j, -l j ≤ B := by
      obtain ⟨B, hB⟩ := (Set.finite_range fun j => -l j).bddAbove
      exact ⟨B, fun j => hB ⟨j, rfl⟩⟩
    have hf : {c : ℕ × ι | Steps R c.1 c.2 i}.Finite := by
      refine ((Set.finite_Iic ⌈x i + B⌉₊).prod (Set.finite_univ (α := ι))).subset fun c hc => ?_
      refine ⟨?_, Set.mem_univ _⟩
      have := h1 _ _ _ hc
      have := hB c.2
      have h3 : (c.1 : ℝ) ≤ ⌈x i + B⌉₊ := le_trans (by linarith) (Nat.le_ceil _)
      exact Set.mem_Iic.2 (by exact_mod_cast h3)
    exact Set.exists_max_image _ (fun c : ℕ × ι => l c.2 + c.1) hf ⟨(0, i), .refl i⟩
  choose c hc hm using h2
  refine ⟨fun i => l (c i).2 + (c i).1, fun i => ?_, fun i => h1 _ _ _ (hc i), fun i j hij => ?_,
    fun i => ⟨_, _, hc i, rfl⟩⟩
  · simpa using hm i (0, i) (.refl i)
  · have := hm j ((c i).1 + 1, (c i).2) ((hc i).tail hij)
    push_cast at this
    linarith

/-- **The push.** Numbers `x i` between `l i` and `r i`, some pairs at least 1 apart in a given
order. They can be moved so that each is `A` plus a whole number or `B` minus one, except for those
with a chain to a lower bound that is not `A` and a chain to an upper bound that is not `B`. -/
theorem push {ι : Type} [Finite ι] {R : ι → ι → Prop} {x l r : ι → ℝ} {A B : ℝ}
    (hl : ∀ i, l i ≤ x i) (hr : ∀ i, x i ≤ r i) (hA : ∀ i, A ≤ l i)
    (hx : ∀ i j, R i j → x i + 1 ≤ x j) : ∃ a : ι → ℝ, (∀ i, l i ≤ a i) ∧ (∀ i, a i ≤ r i) ∧
      (∀ i j, R i j → a i + 1 ≤ a j) ∧ ∀ i, (∃ n : ℕ, a i = A + n) ∨ (∃ n : ℕ, a i = B - n) ∨
        ((∃ j, Relation.ReflTransGen R j i ∧ l j ≠ A) ∧ ∃ j, Relation.ReflTransGen R i j ∧ r j ≠ B) := by
  classical
  obtain ⟨a, a1, a2, a3, a4⟩ := push_down hl hx
  let W : ι → Prop := fun i => ∃ n : ℕ, a i = A + n
  -- the others are pushed up, and stop at the fixed ones
  have hw : ∀ i : {i // ¬ W i}, ∃ u : ℝ, a i ≤ u ∧ u ≤ r i ∧ (∀ w, W w → R i w → u + 1 ≤ a w) ∧
      (u = r i ∨ ∃ w, W w ∧ u + 1 = a w) := fun i => by
    let S : Set ι := {w | W w ∧ R i w}
    have hi : a i ≤ r i := (a2 i).trans (hr i)
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨r i, hi, le_rfl, fun w h1 h2 => absurd (show w ∈ S from ⟨h1, h2⟩) (h ▸ Set.notMem_empty w),
        .inl rfl⟩
    · obtain ⟨w, h1, h2⟩ := Set.exists_min_image S a S.toFinite h
      rcases le_total (r i) (a w - 1) with h3 | h3
      · exact ⟨r i, hi, le_rfl, fun w' h4 h5 => by linarith [h2 w' ⟨h4, h5⟩], .inl rfl⟩
      · exact ⟨a w - 1, by linarith [a3 _ _ h1.2], h3, fun w' h4 h5 => by linarith [h2 w' ⟨h4, h5⟩],
          .inr ⟨w, h1.1, by ring⟩⟩
  choose u u1 u2 u3 u4 using hw
  obtain ⟨b, b1, b2, b3, b4⟩ := push_down (R := fun i j : {i // ¬ W i} => R j i)
    (x := fun i => -a i) (l := fun i => -u i) (fun i => neg_le_neg (u1 i))
    (fun i j h => by linarith [a3 _ _ h])
  have back : ∀ (n : ℕ) (i j : {i // ¬ W i}), Steps (fun i j : {i // ¬ W i} => R j i) n i j →
      Relation.ReflTransGen R j i := fun n i j h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact Relation.ReflTransGen.head h ih
  let g : ι → ℝ := fun i => if h : W i then a i else -b ⟨i, h⟩
  have g1 : ∀ i, W i → g i = a i := fun i h => dite_eq_left h
  have g2 : ∀ i (h : ¬ W i), g i = -b ⟨i, h⟩ := fun i h => dite_eq_right h
  have ga : ∀ i, a i ≤ g i := fun i => by
    by_cases h : W i
    · rw [g1 i h]
    · rw [g2 i h]; linarith [b2 ⟨i, h⟩]
  refine ⟨g, fun i => (a1 i).trans (ga i), fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · by_cases h : W i
    · rw [g1 i h]; exact (a2 i).trans (hr i)
    · rw [g2 i h]; linarith [b1 ⟨i, h⟩, u2 ⟨i, h⟩]
  · by_cases h : W i
    · rw [g1 i h]; exact (a3 _ _ hij).trans (ga j)
    · rw [g2 i h]
      by_cases h' : W j
      · rw [g1 j h']; linarith [b1 ⟨i, h⟩, u3 ⟨i, h⟩ j h' hij]
      · rw [g2 j h']; linarith [b3 ⟨j, h'⟩ ⟨i, h⟩ hij]
  · by_cases h : W i
    · left; rw [g1 i h]; exact h
    obtain ⟨n, j, h1, h2⟩ := b4 ⟨i, h⟩
    have e : g i = u j - n := by rw [g2 i h, h2]; ring
    rcases u4 j with h3 | ⟨w, ⟨N, hN⟩, h3⟩
    · right
      by_cases hB : r j = B
      · left; exact ⟨n, by rw [e, h3, hB]⟩
      · right
        refine ⟨?_, j, back _ _ _ h1, hB⟩
        obtain ⟨n', j', h4, h5⟩ := a4 i
        exact ⟨j', h4.chain, fun h6 => h ⟨n', by rw [h5, h6]⟩⟩
    · left
      have e2 : g i = A + ((N : ℝ) - 1 - n) := by rw [e]; linarith
      have e3 : A ≤ g i := (hA i).trans ((a1 i).trans (ga i))
      have e4 : n + 1 ≤ N := by
        have : ((n + 1 : ℕ) : ℝ) ≤ N := by push_cast; linarith
        exact_mod_cast this
      exact ⟨N - (n + 1), by rw [e2, Nat.cast_sub e4]; push_cast; ring⟩

/-! ## Squares in a row -/

/-- `S` lies before `T` on some horizontal line. -/
def Before (S T : Set (ℝ × ℝ)) : Prop := ∃ v x x', (x, v) ∈ S ∧ (x', v) ∈ T ∧ x < x'

/-- The inside of an upright square with centre `c`. -/
def box (c : ℝ × ℝ) : Set (ℝ × ℝ) := {z | |z.1 - c.1| < 1 / 2 ∧ |z.2 - c.2| < 1 / 2}

/-- `S` contains the segment between any two of its points. -/
def Segments (S : Set (ℝ × ℝ)) : Prop := ∀ z ∈ S, ∀ w ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
  ((1 - t) * z.1 + t * w.1, (1 - t) * z.2 + t * w.2) ∈ S

theorem segment_mem {p : ℝ × ℝ} {θ : ℝ} {z w : ℝ × ℝ} (hz : z ∈ openSquare p θ)
    (hw : w ∈ openSquare p θ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((1 - t) * z.1 + t * w.1, (1 - t) * z.2 + t * w.2) ∈ openSquare p θ := by
  constructor
  · have : ucoord p θ ((1 - t) * z.1 + t * w.1, (1 - t) * z.2 + t * w.2) =
        (1 - t) * ucoord p θ z + t * ucoord p θ w := by simp only [ucoord]; ring
    rw [this]; exact abs_between h0 h1 hz.1 hw.1
  · have : vcoord p θ ((1 - t) * z.1 + t * w.1, (1 - t) * z.2 + t * w.2) =
        (1 - t) * vcoord p θ z + t * vcoord p θ w := by simp only [vcoord]; ring
    rw [this]; exact abs_between h0 h1 hz.2 hw.2

/-- At the heights of an upright square, a convex set that does not meet it stays on one side. -/
theorem one_side {S : Set (ℝ × ℝ)} {c : ℝ × ℝ} (hS : Segments S) (h : Disjoint S (box c)) {z w : ℝ × ℝ}
    (hz : z ∈ S) (hw : w ∈ S) (z2 : |z.2 - c.2| < 1 / 2)
    (w2 : |w.2 - c.2| < 1 / 2) (z1 : z.1 ≤ c.1 - 1 / 2) : w.1 ≤ c.1 - 1 / 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : c.1 + 1 / 2 ≤ w.1 := by
    by_contra h2
    exact Set.disjoint_left.1 h hw ⟨abs_lt.2 ⟨by linarith, by linarith⟩, w2⟩
  have hd : 0 < w.1 - z.1 := by linarith
  have t0 : 0 ≤ (c.1 - z.1) / (w.1 - z.1) := div_nonneg (by linarith) hd.le
  have t1 : (c.1 - z.1) / (w.1 - z.1) ≤ 1 := (div_le_one hd).2 (by linarith)
  refine Set.disjoint_left.1 h (hS _ hz _ hw _ t0 t1) ⟨?_, ?_⟩
  · have : (1 - (c.1 - z.1) / (w.1 - z.1)) * z.1 + (c.1 - z.1) / (w.1 - z.1) * w.1 - c.1 = 0 := by
      field_simp; ring
    dsimp only
    rw [this]; norm_num
  · have : (1 - (c.1 - z.1) / (w.1 - z.1)) * z.2 + (c.1 - z.1) / (w.1 - z.1) * w.2 - c.2 =
      (1 - (c.1 - z.1) / (w.1 - z.1)) * (z.2 - c.2) + (c.1 - z.1) / (w.1 - z.1) * (w.2 - c.2) := by
      ring
    dsimp only
    rw [this]; exact abs_between t0 t1 z2 w2

theorem before_box {S : Set (ℝ × ℝ)} {c : ℝ × ℝ} (hS : Segments S) (h : Disjoint S (box c))
    (hb : Before S (box c)) {w : ℝ × ℝ} (hw : w ∈ S)
    (w2 : |w.2 - c.2| < 1 / 2) : w.1 + 1 / 2 ≤ c.1 := by
  obtain ⟨v, x, x', h1, h2, h3⟩ := hb
  have := one_side hS h h1 hw h2.2 w2 (by
    by_contra h4
    have := abs_lt.1 h2.1
    dsimp only at *
    exact Set.disjoint_left.1 h h1 ⟨abs_lt.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩, h2.2⟩)
  linarith

theorem box_before {S : Set (ℝ × ℝ)} {c : ℝ × ℝ} (hS : Segments S) (h : Disjoint S (box c))
    (hb : Before (box c) S) {w : ℝ × ℝ} (hw : w ∈ S)
    (w2 : |w.2 - c.2| < 1 / 2) : c.1 ≤ w.1 - 1 / 2 := by
  obtain ⟨v, x, x', h1, h2, h3⟩ := hb
  by_contra h4
  have h5 : w.1 ≤ c.1 - 1 / 2 := by
    by_contra h6
    exact Set.disjoint_left.1 h hw ⟨abs_lt.2 ⟨by linarith, by linarith⟩, w2⟩
  have h7 := one_side hS h hw h2 w2 h1.2 h5
  have := abs_lt.1 h1.1
  dsimp only at *
  linarith

theorem boxes_apart {c d : ℝ × ℝ} (h : Disjoint (box c) (box d)) : 1 ≤ |c.1 - d.1| ∨ 1 ≤ |c.2 - d.2| := by
  by_contra hn
  rw [not_or, not_le, not_le, abs_lt, abs_lt] at hn
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hn
  refine Set.disjoint_left.1 h (show ((c.1 + d.1) / 2, (c.2 + d.2) / 2) ∈ box c from ?_) ?_ <;>
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith

theorem Upright.unit {θ : ℝ} (h : Upright θ) (p : ℝ × ℝ) :
    unitSquare p θ = {z | |z.1 - p.1| ≤ 1 / 2 ∧ |z.2 - p.2| ≤ 1 / 2} := by
  have h1 := Real.sin_sq_add_cos_sq θ
  rcases mul_eq_zero.1 h with h0 | h0
  · have : Real.cos θ = 1 ∨ Real.cos θ = -1 := sq_eq_one_iff.1 (by nlinarith)
    ext z
    show (|_| ≤ _ ∧ |_| ≤ _) ↔ (|_| ≤ _ ∧ |_| ≤ _)
    simp only [ucoord, vcoord, h0]
    rcases this with e | e <;> rw [e] <;> simp [← abs_neg (z.1 - p.1), ← abs_neg (z.2 - p.2)]
  · have : Real.sin θ = 1 ∨ Real.sin θ = -1 := sq_eq_one_iff.1 (by nlinarith)
    ext z
    show (|_| ≤ _ ∧ |_| ≤ _) ↔ (|_| ≤ _ ∧ |_| ≤ _)
    simp only [ucoord, vcoord, h0]
    rcases this with e | e <;> rw [e] <;>
      simp [← abs_neg (z.1 - p.1), ← abs_neg (z.2 - p.2), and_comm]

/-- Upright unit squares with centres `c i` in a side `L`, and fixed convex obstacles `S t`. -/
structure Room {κ ι : Type} (L : ℝ) (S : κ → Set (ℝ × ℝ)) (c : ι → ℝ × ℝ) : Prop where
  convex : ∀ t, Segments (S t)
  inside : ∀ i, (1 / 2 ≤ (c i).1 ∧ (c i).1 ≤ L - 1 / 2) ∧ (1 / 2 ≤ (c i).2 ∧ (c i).2 ≤ L - 1 / 2)
  clear : ∀ t i, Disjoint (S t) (box (c i))
  apart : ∀ i j, i ≠ j → 1 ≤ |(c i).1 - (c j).1| ∨ 1 ≤ |(c i).2 - (c j).2|

/-- Upright square `i` is between two obstacles: a chain of upright squares, each before the next on
some horizontal line, leads to it from an obstacle, and another one from it to an obstacle. -/
def Between {κ ι : Type} (S : κ → Set (ℝ × ℝ)) (c : ι → ℝ × ℝ) (i : ι) : Prop :=
  (∃ t j, Before (S t) (box (c j)) ∧
    Relation.ReflTransGen (fun a b => Before (box (c a)) (box (c b))) j i) ∧
  ∃ t j, Before (box (c j)) (S t) ∧
    Relation.ReflTransGen (fun a b => Before (box (c a)) (box (c b))) i j

/-- A set with its two coordinates exchanged. -/
def flip (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {z | (z.2, z.1) ∈ S}

theorem Room.flip {κ ι : Type} {L : ℝ} {S : κ → Set (ℝ × ℝ)} {c : ι → ℝ × ℝ} (P : Room L S c) :
    Room L (fun t => flip (S t)) fun i => ((c i).2, (c i).1) :=
  ⟨fun t _ hz _ hw s h0 h1 => P.convex t _ hz _ hw s h0 h1, fun i => (P.inside i).symm,
    fun t i => Set.disjoint_left.2 fun _ h1 h2 => Set.disjoint_left.1 (P.clear t i) h1 h2.symm,
    fun i j h => (P.apart i j h).symm⟩

/-- A left edge at a whole distance from the left wall, or a right edge at one from the right wall.
Here `x` is the coordinate of the centre. -/
def OnGrid (L x : ℝ) : Prop := (∃ a : ℕ, x = 1 / 2 + a) ∨ ∃ a : ℕ, x = L - 1 / 2 - a

/-- **Pushing across.** The upright squares can be moved across so that each one lands on the grid of
one of the two walls, except for those between two obstacles. -/
theorem push_across {κ ι : Type} [Finite ι] {L : ℝ} {S : κ → Set (ℝ × ℝ)} {c : ι → ℝ × ℝ}
    (P : Room L S c) : ∃ d : ι → ℝ × ℝ, Room L S d ∧ (∀ i, (d i).2 = (c i).2) ∧
      ∀ i, OnGrid L (d i).1 ∨ Between S c i := by
  let R : ι → ι → Prop := fun a b => a ≠ b ∧ Before (box (c a)) (box (c b))
  -- the lower and upper bounds set by the walls and the obstacles
  let lo : ι → Set ℝ := fun i => {1 / 2} ∪ {y | ∃ t, Before (S t) (box (c i)) ∧
    ∃ w ∈ S t, |w.2 - (c i).2| < 1 / 2 ∧ y = w.1 + 1 / 2}
  let hi : ι → Set ℝ := fun i => {L - 1 / 2} ∪ {y | ∃ t, Before (box (c i)) (S t) ∧
    ∃ w ∈ S t, |w.2 - (c i).2| < 1 / 2 ∧ y = w.1 - 1 / 2}
  have lo1 : ∀ i, ∀ y ∈ lo i, y ≤ (c i).1 := fun i y hy => by
    rcases hy with h | ⟨t, h1, w, h2, h3, rfl⟩
    · rw [Set.mem_singleton_iff.1 h]; exact (P.inside i).1.1
    · exact before_box (P.convex t) (P.clear t i) h1 h2 h3
  have hi1 : ∀ i, ∀ y ∈ hi i, (c i).1 ≤ y := fun i y hy => by
    rcases hy with h | ⟨t, h1, w, h2, h3, rfl⟩
    · rw [Set.mem_singleton_iff.1 h]; exact (P.inside i).1.2
    · exact box_before (P.convex t) (P.clear t i) h1 h2 h3
  have lo2 : ∀ i, (1 / 2 : ℝ) ∈ lo i := fun i => .inl rfl
  have hi2 : ∀ i, L - 1 / 2 ∈ hi i := fun i => .inl rfl
  have step : ∀ i j, R i j → (c i).1 + 1 ≤ (c j).1 := fun i j ⟨hij, v, x, x', h1, h2, h3⟩ => by
    have a1 := abs_lt.1 h1.1
    have a2 := abs_lt.1 h1.2
    have b1 := abs_lt.1 h2.1
    have b2 := abs_lt.1 h2.2
    dsimp only at *
    rcases P.apart i j hij with h | h <;> rcases le_abs.1 h with h | h <;> linarith
  obtain ⟨a, a1, a2, a3, a4⟩ := push (R := R) (x := fun i => (c i).1) (l := fun i => sSup (lo i))
    (r := fun i => sInf (hi i)) (A := 1 / 2) (B := L - 1 / 2)
    (fun i => csSup_le ⟨_, lo2 i⟩ (lo1 i)) (fun i => le_csInf ⟨_, hi2 i⟩ (hi1 i))
    (fun i => le_csSup ⟨_, lo1 i⟩ (lo2 i)) step
  have a1' : ∀ i, ∀ y ∈ lo i, y ≤ a i := fun i y hy => (le_csSup ⟨_, lo1 i⟩ hy).trans (a1 i)
  have a2' : ∀ i, ∀ y ∈ hi i, a i ≤ y := fun i y hy => (a2 i).trans (csInf_le ⟨_, hi1 i⟩ hy)
  refine ⟨fun i => (a i, (c i).2), ⟨P.convex, fun i => ⟨⟨a1' i _ (lo2 i), a2' i _ (hi2 i)⟩,
    (P.inside i).2⟩, fun t i => Set.disjoint_left.2 fun z h1 ⟨h2, h3⟩ => ?_, fun i j hij => ?_⟩,
    fun i => rfl, fun i => ?_⟩
  · have h2 := abs_lt.1 h2
    dsimp only at h2 h3
    have c0 : ((c i).1, z.2) ∈ box (c i) := ⟨by simp, h3⟩
    rcases lt_trichotomy z.1 (c i).1 with h | h | h
    · have := a1' i (z.1 + 1 / 2) (.inr ⟨t, ⟨z.2, z.1, _, h1, c0, h⟩, z, h1, h3, rfl⟩)
      linarith
    · exact Set.disjoint_left.1 (P.clear t i) h1 ⟨by rw [h]; simp, h3⟩
    · have := a2' i (z.1 - 1 / 2) (.inr ⟨t, ⟨z.2, _, z.1, c0, h1, h⟩, z, h1, h3, rfl⟩)
      linarith
  · rcases le_or_gt 1 |(c i).2 - (c j).2| with h | h
    · exact .inr h
    left
    have h' := abs_lt.1 h
    have ci : ((c i).1, ((c i).2 + (c j).2) / 2) ∈ box (c i) :=
      ⟨by simp, abs_lt.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩
    have cj : ((c j).1, ((c i).2 + (c j).2) / 2) ∈ box (c j) :=
      ⟨by simp, abs_lt.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩
    rcases P.apart i j hij with h5 | h5
    · rcases le_abs.1 h5 with h6 | h6
      · have := a3 j i ⟨hij.symm, _, _, _, cj, ci, by linarith⟩
        exact le_abs.2 (.inl (by dsimp only; linarith))
      · have := a3 i j ⟨hij, _, _, _, ci, cj, by linarith⟩
        exact le_abs.2 (.inr (by dsimp only; linarith))
    · exact absurd h5 (not_le.2 h)
  · have lift : ∀ x y, Relation.ReflTransGen R x y →
        Relation.ReflTransGen (fun a b => Before (box (c a)) (box (c b))) x y := fun x y h =>
      h.lift id fun a b hab => hab.2
    rcases a4 i with h | h | ⟨⟨j, h1, h2⟩, j', h3, h4⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · right
      constructor
      · by_contra hn
        refine h2 ?_
        have : lo j = {1 / 2} := Set.union_eq_left.2 fun y hy => by
          obtain ⟨t, h5, -⟩ := hy
          exact absurd ⟨t, j, h5, lift _ _ h1⟩ hn
        rw [this, csSup_singleton]
      · by_contra hn
        refine h4 ?_
        have : hi j' = {L - 1 / 2} := Set.union_eq_left.2 fun y hy => by
          obtain ⟨t, h5, -⟩ := hy
          exact absurd ⟨t, j', h5, lift _ _ h3⟩ hn
        rw [this, csInf_singleton]

/-- **Pushing up and down.** The same with the two coordinates exchanged. -/
theorem push_upwards {κ ι : Type} [Finite ι] {L : ℝ} {S : κ → Set (ℝ × ℝ)} {c : ι → ℝ × ℝ}
    (P : Room L S c) : ∃ d : ι → ℝ × ℝ, Room L S d ∧ (∀ i, (d i).1 = (c i).1) ∧
      ∀ i, OnGrid L (d i).2 ∨ Between (fun t => flip (S t)) (fun i => ((c i).2, (c i).1)) i := by
  obtain ⟨d, h1, h2, h3⟩ := push_across P.flip
  exact ⟨fun i => ((d i).2, (d i).1), h1.flip, h2, h3⟩

/-- **The push.** First across, then up and down. The second push changes no first coordinate. -/
theorem push_both {κ ι : Type} [Finite ι] {L : ℝ} {S : κ → Set (ℝ × ℝ)} {c : ι → ℝ × ℝ}
    (P : Room L S c) : ∃ d e : ι → ℝ × ℝ, Room L S d ∧ Room L S e ∧ (∀ i, (d i).2 = (c i).2) ∧
      (∀ i, (e i).1 = (d i).1) ∧ ∀ i, (OnGrid L (e i).1 ∨ Between S c i) ∧
        (OnGrid L (e i).2 ∨ Between (fun t => flip (S t)) (fun i => ((d i).2, (d i).1)) i) := by
  obtain ⟨d, d1, d2, d3⟩ := push_across P
  obtain ⟨e, e1, e2, e3⟩ := push_upwards d1
  exact ⟨d, e, d1, e1, d2, e2, fun i => ⟨by rw [e2]; exact d3 i, e3 i⟩⟩

/-! ## The hole -/

theorem OnGrid.cell {m : ℕ} {L x : ℝ} (hL : L < m + 1) (h : OnGrid L x) (h1 : 1 / 2 ≤ x)
    (h2 : x ≤ L - 1 / 2) : ∃ c < m + 1, x = 1 / 2 + (c : ℕ) ∨ x = 1 / 2 + (c : ℕ) - (m + 1 - L) := by
  rcases h with ⟨a, h⟩ | ⟨a, h⟩
  · have : (a : ℝ) < (m + 1 : ℕ) := by push_cast; linarith
    exact ⟨a, by exact_mod_cast this, .inl h⟩
  · have : (a : ℝ) < (m : ℕ) := by linarith
    have ha : a < m := by exact_mod_cast this
    refine ⟨m - a, by omega, .inr ?_⟩
    rw [Nat.cast_sub ha.le]; linarith

/-- **The hole.** If all upright squares lie on the grid of a wall in both directions, they fill
different cells of an `m + 1` by `m + 1` grid. Every column and every row has another cell. -/
theorem hole {κ ι : Type} [Fintype ι] {m : ℕ} {L : ℝ} (hL0 : m < L) (hL : L < m + 1)
    {S : κ → Set (ℝ × ℝ)} {p : ι → ℝ × ℝ} (P : Room L S p) (hx : ∀ i, OnGrid L (p i).1)
    (hy : ∀ i, OnGrid L (p i).2) :
    ∃ H : Finset (ℕ × ℕ), H ⊆ range (m + 1) ×ˢ range (m + 1) ∧
      H.card + Fintype.card ι = (m + 1) * (m + 1) ∧
      (∀ a < m + 1, ∃ b, (a, b) ∈ H) ∧ (∀ b < m + 1, ∃ a, (a, b) ∈ H) ∧
      ∃ c : ι → ℕ × ℕ, Function.Injective c ∧
        (∀ x, (∃ i, c i = x) ↔ x ∈ range (m + 1) ×ˢ range (m + 1) ∧ x ∉ H) ∧ ∀ i,
          ((p i).1 = 1 / 2 + (c i).1 ∨ (p i).1 = 1 / 2 + (c i).1 - (m + 1 - L)) ∧
          ((p i).2 = 1 / 2 + (c i).2 ∨ (p i).2 = 1 / 2 + (c i).2 - (m + 1 - L)) := by
  classical
  have h1 : ∀ i, ∃ c : ℕ × ℕ, c ∈ range (m + 1) ×ˢ range (m + 1) ∧
      ((p i).1 = 1 / 2 + c.1 ∨ (p i).1 = 1 / 2 + c.1 - (m + 1 - L)) ∧
      ((p i).2 = 1 / 2 + c.2 ∨ (p i).2 = 1 / 2 + c.2 - (m + 1 - L)) := fun i => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := P.inside i
    obtain ⟨c, c1, c2⟩ := (hx i).cell hL a1 a2
    obtain ⟨d, d1, d2⟩ := (hy i).cell hL a3 a4
    exact ⟨(c, d), mem_product.2 ⟨mem_range.2 c1, mem_range.2 d1⟩, c2, d2⟩
  choose c hc using h1
  have near : ∀ {x y : ℝ} {a : ℕ}, (x = 1 / 2 + a ∨ x = 1 / 2 + a - (m + 1 - L)) →
      (y = 1 / 2 + a ∨ y = 1 / 2 + a - (m + 1 - L)) → |x - y| < 1 := fun h h' => by
    rw [abs_lt]
    rcases h with h | h <;> rcases h' with h' | h' <;> constructor <;> linarith
  have inj : Function.Injective c := fun i j h => by
    by_contra hij
    obtain ⟨-, i1, i2⟩ := hc i
    obtain ⟨-, j1, j2⟩ := hc j
    rw [← h] at j1 j2
    rcases P.apart i j hij with h3 | h3
    · exact absurd h3 (not_le.2 (near i1 j1))
    · exact absurd h3 (not_le.2 (near i2 j2))
  have sub : univ.image c ⊆ range (m + 1) ×ˢ range (m + 1) :=
    image_subset_iff.2 fun i _ => (hc i).1
  -- `m + 1` squares in one row or column would need too much room
  have full : ∀ f : ℕ → ℕ × ℕ, (∀ a < m + 1, ∃ i, c i = f a) → ∀ g g' : ι → ℝ,
      (∀ i, 1 / 2 ≤ g i ∧ g i ≤ L - 1 / 2) →
      (∀ i j, i ≠ j → 1 ≤ |g i - g j| ∨ 1 ≤ |g' i - g' j|) → Function.Injective f →
      (∀ i j a b, c i = f a → c j = f b → |g' i - g' j| < 1) → False :=
    fun f h g g' hg ha hf hn => by
      have h' : ∀ a : Fin (m + 1), ∃ i, c i = f a := fun a => h a a.2
      choose e e2 using h'
      have := spaced hL univ (fun a => g (e a)) (fun a _ => hg _) fun a _ b _ hab => by
        have : e a ≠ e b := fun h => hab (Fin.ext (hf (by rw [← e2, ← e2, h])))
        rcases ha _ _ this with h3 | h3
        · exact h3
        · exact absurd h3 (not_le.2 (hn _ _ _ _ (e2 a) (e2 b)))
      rw [card_univ, Fintype.card_fin] at this
      omega
  have inH : ∀ x ∈ range (m + 1) ×ˢ range (m + 1),
      x ∉ (range (m + 1) ×ˢ range (m + 1)) \ univ.image c → ∃ i, c i = x := fun x h h' => by
    rw [mem_sdiff, not_and, not_not] at h'
    obtain ⟨i, -, e⟩ := mem_image.1 (h' h)
    exact ⟨i, e⟩
  refine ⟨(range (m + 1) ×ˢ range (m + 1)) \ univ.image c, sdiff_subset, ?_, fun a ha => ?_,
    fun b hb => ?_, c, inj, fun x => ⟨?_, fun h => inH x h.1 h.2⟩, fun i => (hc i).2⟩
  · have := card_le_card sub
    rw [card_image_of_injective _ inj, card_product, card_range, card_univ] at this
    rw [card_sdiff_of_subset sub, card_image_of_injective _ inj, card_product, card_range, card_univ]
    omega
  · by_contra hn
    rw [not_exists] at hn
    refine full (fun b => (a, b)) (fun b hb => inH _ (mem_product.2 ⟨mem_range.2 ha, mem_range.2 hb⟩)
      (hn b)) (fun i => (p i).2) (fun i => (p i).1) (fun i => (P.inside i).2)
      (fun i j h => (P.apart i j h).symm) (fun _ _ h => (Prod.ext_iff.1 h).2)
      fun i j _ _ e1 e2 => ?_
    have i1 := (hc i).2.1
    have j1 := (hc j).2.1
    rw [e1] at i1
    rw [e2] at j1
    exact near i1 j1
  · by_contra hn
    rw [not_exists] at hn
    refine full (fun a => (a, b)) (fun a ha => inH _ (mem_product.2 ⟨mem_range.2 ha, mem_range.2 hb⟩)
      (hn a)) (fun i => (p i).1) (fun i => (p i).2) (fun i => (P.inside i).1)
      P.apart (fun _ _ h => (Prod.ext_iff.1 h).1) fun i j _ _ e1 e2 => ?_
    have i1 := (hc i).2.2
    have j1 := (hc j).2.2
    rw [e1] at i1
    rw [e2] at j1
    exact near i1 j1
  · rintro ⟨i, rfl⟩
    exact ⟨(hc i).1, fun h => (mem_sdiff.1 h).2 (mem_image_of_mem c (mem_univ i))⟩

/-! ## Packings of squares -/

/-- A square with sides multiplied by `1 / r`, about the origin. -/
def scaled (r : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {z | (r * z.1, r * z.2) ∈ S}

theorem segments_scaled (r : ℝ) (p : ℝ × ℝ) (θ : ℝ) : Segments (scaled r (openSquare p θ)) :=
  fun z hz w hw t h0 h1 => by
    have h := segment_mem (z := (r * z.1, r * z.2)) (w := (r * w.1, r * w.2)) hz hw h0 h1
    have e : (r * ((1 - t) * z.1 + t * w.1), r * ((1 - t) * z.2 + t * w.2)) =
        ((1 - t) * (r * z.1) + t * (r * w.1), (1 - t) * (r * z.2) + t * (r * w.2)) :=
      Prod.ext (by dsimp only; ring) (by dsimp only; ring)
    rw [← e] at h
    exact h

/-- **Squares of small tilt count as upright.** Let `T` contain every square whose width
`|cos θ| + |sin θ|` is more than `1 / r`, with `0 < r ≤ 1`. Then upright squares of side `r` fit into
the others. In units of `r` they are unit squares in side `L / r`, and the squares in `T` are obstacles. -/
theorem room {n : ℕ} {L r : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hr : 0 < r) (hr1 : r ≤ 1) (T : Finset (Fin n))
    (hT : ∀ i ∉ T, r * (|Real.cos (θ i)| + |Real.sin (θ i)|) ≤ 1) :
    Room (L / r) (fun t : {i // i ∈ T} => scaled r (openSquare (p t) (θ t)))
      fun i : {i // i ∉ T} => ((p i).1 / r, (p i).2 / r) := by
  have small : ∀ i : {i // i ∉ T}, ∀ z ∈ box ((p i).1 / r, (p i).2 / r),
      (r * z.1, r * z.2) ∈ openSquare (p i) (θ i) := fun i z ⟨h1, h2⟩ => by
    have e : ∀ x y : ℝ, |x - y / r| < 1 / 2 → |r * x - y| < r / 2 := fun x y h => by
      have : r * x - y = r * (x - y / r) := by field_simp
      rw [this, abs_mul, abs_of_pos hr]
      linarith [mul_lt_mul_of_pos_left h hr]
    have h1 := e _ _ h1
    have h2 := e _ _ h2
    have c0 := abs_nonneg (Real.cos (θ i))
    have s0 := abs_nonneg (Real.sin (θ i))
    have w0 := one_le_width (θ i)
    have hw := hT i i.2
    have m1 := abs_nonneg (r * z.1 - (p i).1)
    have m2 := abs_nonneg (r * z.2 - (p i).2)
    have k : ∀ x y, |x| < r / 2 → |y| < r / 2 →
        |x| * |Real.cos (θ i)| + |y| * |Real.sin (θ i)| < 1 / 2 := fun x y hx hy => by
      rcases c0.eq_or_lt with h | h
      · rw [← h] at w0 hw ⊢
        nlinarith [mul_lt_mul_of_pos_right hy (by linarith : 0 < |Real.sin (θ i)|)]
      · nlinarith [mul_lt_mul_of_pos_right hx h, mul_le_mul_of_nonneg_right hy.le s0]
    constructor
    · refine lt_of_le_of_lt ?_ (k _ _ h1 h2)
      simp only [ucoord]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul]
    · refine lt_of_le_of_lt ?_ (k _ _ h2 h1)
      simp only [vcoord]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_neg]; ring
  refine ⟨fun t => segments_scaled _ _ _, fun i => ?_, fun t i => ?_, fun i j hij => ?_⟩
  · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := centre_in (P.inside i)
    have h : ∀ x, 1 / 2 ≤ x → x ≤ L - 1 / 2 → 1 / 2 ≤ x / r ∧ x / r ≤ L / r - 1 / 2 := fun x h1 h2 => by
      constructor
      · rw [le_div_iff₀ hr]; linarith
      · rw [div_le_iff₀ hr, sub_mul, div_mul_cancel₀ _ hr.ne']; linarith
    exact ⟨h _ a1 a2, h _ a3 a4⟩
  · exact Set.disjoint_left.2 fun z h1 h2 =>
      Set.disjoint_left.1 (P.disjoint t i fun e => i.2 (e ▸ t.2)) h1 (small i z h2)
  · exact boxes_apart (Set.disjoint_left.2 fun z h1 h2 =>
      Set.disjoint_left.1 (P.disjoint i j fun e => hij (Subtype.ext e)) (small i z h1) (small j z h2))

/-- One factor `r` serves all squares whose width is below `(m + 1) / L`. -/
theorem exists_factor {n m : ℕ} {L : ℝ} (hL0 : 0 < L) (hL : L < m + 1) (θ : Fin n → ℝ)
    (T : Finset (Fin n)) (hT : ∀ i ∉ T, |Real.cos (θ i)| + |Real.sin (θ i)| < (m + 1) / L) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ L / r < m + 1 ∧
      ∀ i ∉ T, r * (|Real.cos (θ i)| + |Real.sin (θ i)|) ≤ 1 := by
  classical
  let F : Finset ℝ := insert 1 (Tᶜ.image fun i => |Real.cos (θ i)| + |Real.sin (θ i)|)
  have hF : F.Nonempty := ⟨1, mem_insert_self _ _⟩
  have h1 : 1 ≤ F.max' hF := le_max' _ _ (mem_insert_self _ _)
  have h2 : F.max' hF < (m + 1) / L := by
    rw [max'_lt_iff]
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · rwa [one_lt_div hL0]
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      exact hT i (mem_compl.1 hi)
  have h3 : 0 < F.max' hF := by linarith
  refine ⟨1 / F.max' hF, by positivity, (div_le_one h3).2 h1, ?_, fun i hi => ?_⟩
  · rw [div_div_eq_mul_div, div_one]
    rwa [lt_div_iff₀ hL0, mul_comm] at h2
  · rw [one_div_mul_eq_div, div_le_one h3]
    exact le_max' F _ (mem_insert_of_mem (mem_image_of_mem (fun i => |Real.cos (θ i)| + |Real.sin (θ i)|)
      (mem_compl.2 hi)))

/-- **The hole of a packing.** `m (m + 1)` squares lie in side `L` with `m < L < m + 1`, and `r` is a
factor as in `room` with `L / r < m + 1`. It is 1 if all squares outside `T` are upright, and
`exists_factor` gives one if they have width below `(m + 1) / L`. The squares outside `T`, shrunk to
upright ones of side `r` and measured in units of `r`, can be pushed from `p i / r` to `d` and then to
`e`. If all land on the grid, the hole they leave has `T + (m + 1)` cells. -/
theorem packing_hole {m : ℕ} {L : ℝ} (hL0 : m < L)
    {p : Fin (m * (m + 1)) → ℝ × ℝ} {θ : Fin (m * (m + 1)) → ℝ}
    (P : IsPacking (m * (m + 1)) L p θ) (T : Finset (Fin (m * (m + 1)))) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hr2 : L / r < m + 1)
    (hT : ∀ i ∉ T, r * (|Real.cos (θ i)| + |Real.sin (θ i)|) ≤ 1) :
    ∃ d e : {i // i ∉ T} → ℝ × ℝ,
      Room (L / r) (fun t : {i // i ∈ T} => scaled r (openSquare (p t) (θ t))) d ∧
      Room (L / r) (fun t : {i // i ∈ T} => scaled r (openSquare (p t) (θ t))) e ∧
      (∀ i, OnGrid (L / r) (e i).1 ∨ Between (fun t : {i // i ∈ T} =>
        scaled r (openSquare (p t) (θ t))) (fun i : {i // i ∉ T} => ((p i).1 / r, (p i).2 / r)) i) ∧
      (∀ i, OnGrid (L / r) (e i).2 ∨ Between (fun t : {i // i ∈ T} =>
        flip (scaled r (openSquare (p t) (θ t)))) (fun i => ((d i).2, (d i).1)) i) ∧
      ((∀ i, OnGrid (L / r) (e i).1 ∧ OnGrid (L / r) (e i).2) →
        ∃ H : Finset (ℕ × ℕ), H ⊆ range (m + 1) ×ˢ range (m + 1) ∧ H.card = T.card + (m + 1) ∧
          (∀ a < m + 1, ∃ b, (a, b) ∈ H) ∧ (∀ b < m + 1, ∃ a, (a, b) ∈ H) ∧
          ∃ c : {i // i ∉ T} → ℕ × ℕ, Function.Injective c ∧
            (∀ x, (∃ i, c i = x) ↔ x ∈ range (m + 1) ×ˢ range (m + 1) ∧ x ∉ H) ∧ ∀ i,
              ((e i).1 = 1 / 2 + (c i).1 ∨ (e i).1 = 1 / 2 + (c i).1 - (m + 1 - L / r)) ∧
              ((e i).2 = 1 / 2 + (c i).2 ∨ (e i).2 = 1 / 2 + (c i).2 - (m + 1 - L / r))) := by
  classical
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨d, e, d1, e1, -, -, h⟩ := push_both (room P hr hr1 T hT)
  refine ⟨d, e, d1, e1, fun i => (h i).1, fun i => (h i).2, fun g => ?_⟩
  have h3 : m < L / r := by rw [lt_div_iff₀ hr]; nlinarith
  obtain ⟨H, h4, h5, h6⟩ := hole h3 hr2 e1 (fun i => (g i).1) fun i => (g i).2
  refine ⟨H, h4, ?_, h6⟩
  have h7 : Fintype.card {i // i ∉ T} + T.card = m * (m + 1) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have : T.card ≤ m * (m + 1) := by simpa using card_le_univ T
    omega
  have : (m + 1) * (m + 1) = m * (m + 1) + (m + 1) := by ring
  omega

end Theory
