import Theory.Push

/-!
# Counting whole units gap by gap

Cut the tilted squares out of a line. What is left is a set of gaps, and a gap of length `g` holds at
most `⌊g⌋` upright squares. On the middle lines these numbers add up to at least the number of upright
squares. The search programs use the count in this form.
-/

namespace Theory

open Sq26 Finset

/-- The upright squares that belong to the line at height `v`: it meets the inside or the lower edge. -/
noncomputable def onLine {n : ℕ} (p : Fin n → ℝ × ℝ) (T : Finset (Fin n)) (v : ℝ) : Finset (Fin n) :=
  Tᶜ.filter fun i => (p i).2 - 1 / 2 ≤ v ∧ v < (p i).2 + 1 / 2

/-- An open interval covered by finitely many disjoint closed intervals lies in one of them. -/
theorem in_one_gap {G : Type} [Finite G] {a b : G → ℝ}
    (hd : ∀ g h, g ≠ h → Disjoint (Set.Icc (a g) (b g)) (Set.Icc (a h) (b h))) {x y : ℝ} (hxy : x < y)
    (hc : ∀ z ∈ Set.Ioo x y, ∃ g, z ∈ Set.Icc (a g) (b g)) : ∃ g, a g ≤ x ∧ y ≤ b g := by
  obtain ⟨g, hg⟩ := hc ((x + y) / 2) ⟨by linarith, by linarith⟩
  have key : Set.Ioo x y ⊆ Set.Icc (a g) (b g) := fun z hz => by
    by_contra hn
    have c1 : IsClosed (⋃ h : {h // h ≠ g}, Set.Icc (a h) (b h)) :=
      isClosed_iUnion_of_finite fun _ => isClosed_Icc
    obtain ⟨w, -, h1, h2⟩ := isPreconnected_closed_iff.1 isPreconnected_Ioo _ _ isClosed_Icc c1
      (fun z hz => by
        obtain ⟨h, hh⟩ := hc z hz
        by_cases e : h = g
        · exact .inl (e ▸ hh)
        · exact .inr (Set.mem_iUnion.2 ⟨⟨h, e⟩, hh⟩))
      ⟨_, ⟨by linarith, by linarith⟩, hg⟩
      (by
        obtain ⟨h, hh⟩ := hc z hz
        exact ⟨z, hz, Set.mem_iUnion.2 ⟨⟨h, fun e => hn (e ▸ hh)⟩, hh⟩⟩)
    obtain ⟨⟨h, e⟩, h3⟩ := Set.mem_iUnion.1 h2
    exact Set.disjoint_left.1 (hd g h (Ne.symm e)) h1 h3
  have h1 := (Set.Icc_subset_Icc_iff hxy.le).1
    (closure_Ioo hxy.ne ▸ closure_minimal key isClosed_Icc)
  exact ⟨g, h1⟩

/-- **One line.** Let disjoint closed intervals cover what the squares in `T` leave of `[0, L]` just
above height `v`. Then the line has at most as many upright squares as whole units fit into them. -/
theorem gap_count {n : ℕ} {L : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (T : Finset (Fin n)) (hT : ∀ i ∉ T, Upright (θ i)) (v : ℝ) {G : Type} [Fintype G] {a b : G → ℝ}
    (hd : ∀ g h, g ≠ h → Disjoint (Set.Icc (a g) (b g)) (Set.Icc (a h) (b h)))
    (hc : ∀ x ∈ Set.Icc 0 L, (∀ i ∈ T, x ∉ justAbove (openSquare (p i) (θ i)) v) →
      ∃ g, x ∈ Set.Icc (a g) (b g)) : (onLine p T v).card ≤ ∑ g, ⌊b g - a g⌋₊ := by
  classical
  have mem : ∀ i ∈ onLine p T v, i ∉ T ∧ (p i).2 - 1 / 2 ≤ v ∧ v < (p i).2 + 1 / 2 := fun i hi => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    exact ⟨mem_compl.1 h1, h2⟩
  have h1 : ∀ i, ∃ g : Option G, i ∈ onLine p T v →
      ∃ g', g = some g' ∧ a g' ≤ (p i).1 - 1 / 2 ∧ (p i).1 + 1 / 2 ≤ b g' := fun i => by
    by_cases hi : i ∈ onLine p T v
    swap
    · exact ⟨none, fun h => absurd h hi⟩
    obtain ⟨h1, h2, h3⟩ := mem i hi
    have tr : Set.Ioo ((p i).1 - 1 / 2) ((p i).1 + 1 / 2) ⊆ justAbove (openSquare (p i) (θ i)) v := by
      intro x hx
      rw [(hT i h1).square, mem_above]
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h3)] with e he
      refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith [hx.1, hx.2, he.1, he.2]
    obtain ⟨g, hg⟩ := in_one_gap hd (by linarith : (p i).1 - 1 / 2 < (p i).1 + 1 / 2) fun z hz =>
      hc z (above_sub (P.inside i) (tr hz)) fun t ht h =>
        Set.disjoint_left.1 (above_disjoint (P.disjoint t i fun e => h1 (e ▸ ht)) v) h (tr hz)
    exact ⟨some g, fun _ => ⟨g, rfl, hg⟩⟩
  choose f hf using h1
  have h2 : onLine p T v ⊆ univ.biUnion fun g : G => (onLine p T v).filter fun i => f i = some g :=
    fun i hi => by
      obtain ⟨g, h, -⟩ := hf i hi
      exact mem_biUnion.2 ⟨g, mem_univ g, mem_filter.2 ⟨hi, h⟩⟩
  refine (card_le_card h2).trans (card_biUnion_le.trans (sum_le_sum fun g _ => ?_))
  refine spaced (L := b g - a g) (Nat.lt_floor_add_one _) _ (fun i => (p i).1 - a g) (fun i hi => ?_)
    fun i hi j hj hij => ?_
  · obtain ⟨h3, h4⟩ := mem_filter.1 hi
    obtain ⟨g', e, h5, h6⟩ := hf i h3
    rw [h4, Option.some_inj] at e
    subst e
    constructor <;> linarith
  · obtain ⟨i1, i2, i3⟩ := mem i (mem_filter.1 hi).1
    obtain ⟨j1, j2, j3⟩ := mem j (mem_filter.1 hj).1
    have h3 := P.disjoint i j hij
    rw [(hT i i1).square, (hT j j1).square] at h3
    rw [sub_sub_sub_cancel_right]
    rcases boxes_apart h3 with h | h
    · exact h
    · rcases le_abs.1 h with h | h <;> linarith

/-- **Theorem 1.** The whole units in the gaps of the middle lines number at least as many as the
upright squares, for any number of squares in a side `L < m + 1`. -/
theorem gaps_ge {n m : ℕ} {L : ℝ} (hL : L < m + 1) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) (T : Finset (Fin n)) (hT : ∀ i ∉ T, Upright (θ i)) {G : ℕ → Type}
    [∀ j, Fintype (G j)] {a b : ∀ j, G j → ℝ}
    (hd : ∀ j g h, g ≠ h → Disjoint (Set.Icc (a j g) (b j g)) (Set.Icc (a j h) (b j h)))
    (hc : ∀ j < m, ∀ x ∈ Set.Icc 0 L,
      (∀ i ∈ T, x ∉ justAbove (openSquare (p i) (θ i)) (midline m L j)) →
        ∃ g, x ∈ Set.Icc (a j g) (b j g)) :
    n ≤ T.card + ∑ j ∈ range m, ∑ g, ⌊b j g - a j g⌋₊ := by
  classical
  have h1 : ∑ j ∈ range m, (onLine p T (midline m L j)).card = Tᶜ.card := by
    have : (∑ j ∈ range m, ((onLine p T (midline m L j)).card : ℝ)) = (Tᶜ.card : ℝ) := by
      have e : ∀ j, ((onLine p T (midline m L j)).card : ℝ) =
          ∑ i ∈ Tᶜ, chord (p i) (θ i) (midline m L j) := fun j => by
        rw [onLine, card_filter, Nat.cast_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [(hT i (mem_compl.1 hi)).chord]
        split_ifs <;> simp
      rw [sum_congr rfl fun j _ => e j, sum_comm,
        sum_congr rfl fun i hi => upright_once hL (hT i (mem_compl.1 hi)) (P.inside i)]
      simp
    exact_mod_cast this
  have h2 := sum_le_sum fun j hj => gap_count P T hT (midline m L j) (hd j) (hc j (mem_range.1 hj))
  rw [h1, card_compl, Fintype.card_fin] at h2
  omega

end Theory
