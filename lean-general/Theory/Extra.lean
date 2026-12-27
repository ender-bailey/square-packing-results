import Theory.Pattern

/-!
# Result 6, the count: one extra hole

`all_blocked`: in a `k` by `k` grid with at most `k + 1` holes and `k ≥ 8`, some row or column has no
hole, or there is an opposing pair.

A hole that is alone in its row and in its column can be deleted with them, and this never creates an
opposing pair. So every exception of size `k + 1` comes from one of size `k`. The exceptions are
listed from size 3 up by the functions below, which the kernel runs. None is left at size 8.
-/

namespace Theory

open Finset

/-- What keeps holes away from a corner: `A = (i, j)` and `B = (i + 1, j + 1)`, or
`A = (i + 1, j)` and `B = (i, j + 1)`, have filled runs behind them to the walls. -/
def clearUp (i j : ℕ) (x : ℕ × ℕ) : Prop :=
  ¬(x.2 = j ∧ x.1 ≤ i) ∧ ¬(x.1 = i ∧ x.2 ≤ j) ∧ ¬(x.2 = j + 1 ∧ i < x.1) ∧ ¬(x.1 = i + 1 ∧ j < x.2)
def clearDown (i j : ℕ) (x : ℕ × ℕ) : Prop :=
  ¬(x.2 = j ∧ i < x.1) ∧ ¬(x.1 = i + 1 ∧ x.2 ≤ j) ∧ ¬(x.2 = j + 1 ∧ x.1 ≤ i) ∧ ¬(x.1 = i ∧ j < x.2)

instance (i j x) : Decidable (clearUp i j x) := by unfold clearUp; infer_instance
instance (i j x) : Decidable (clearDown i j x) := by unfold clearDown; infer_instance

/-- A row or a column without holes, or an opposing pair. -/
def Blocked (k : ℕ) (H : Finset (ℕ × ℕ)) : Prop :=
  (∃ j < k, ∀ x ∈ H, x.2 ≠ j) ∨ (∃ i < k, ∀ x ∈ H, x.1 ≠ i) ∨
    ∃ i < k - 1, ∃ j < k - 1, (∀ x ∈ H, clearUp i j x) ∨ ∀ x ∈ H, clearDown i j x

/-- The place of `x` once a new line `t` is put in. -/
def shift (t x : ℕ) : ℕ := if x < t then x else x + 1

/-- Put in a new row and column that hold only the hole `z`. -/
def ins (z : ℕ × ℕ) (H : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  insert z (H.image fun x => (shift z.1 x.1, shift z.2 x.2))

theorem Blocked.ins {k : ℕ} {H : Finset (ℕ × ℕ)} {z : ℕ × ℕ} (h1 : z.1 ≤ k) (h2 : z.2 ≤ k)
    (B : Blocked k H) : Blocked (k + 1) (ins z H) := by
  obtain ⟨c, r⟩ := z
  dsimp only at h1 h2
  have all : ∀ Q : ℕ × ℕ → Prop, Q (c, r) → (∀ x ∈ H, Q (shift c x.1, shift r x.2)) →
      ∀ x ∈ Theory.ins (c, r) H, Q x := fun Q a b x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact a
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact b y hy
  rcases B with ⟨j, hj, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, j, hj, h⟩
  · refine Or.inl ⟨shift r j, by unfold shift; split <;> omega, all (fun x => x.2 ≠ shift r j) ?_ ?_⟩
    · dsimp only; unfold shift; split <;> omega
    · intro x hx
      have := h x hx
      dsimp only; unfold shift; split <;> split <;> omega
  · refine Or.inr (Or.inl ⟨shift c i, by unfold shift; split <;> omega,
      all (fun x => x.1 ≠ shift c i) ?_ ?_⟩)
    · dsimp only; unfold shift; split <;> omega
    · intro x hx
      have := h x hx
      dsimp only; unfold shift; split <;> split <;> omega
  · refine Or.inr (Or.inr ?_)
    -- the new corner
    obtain ⟨I, J, hI, hJ, hup⟩ : ∃ I J, I < k + 1 - 1 ∧ J < k + 1 - 1 ∧
        ((∀ x ∈ H, clearUp i j x) → ∀ x ∈ Theory.ins (c, r) H, clearUp I J x) := by
      by_cases hc : c = i + 1
      · by_cases hr : r = j + 1
        · refine ⟨c, j, by omega, by omega, fun h => all _ ?_ fun x hx => ?_⟩
          · simp only [clearUp]; omega
          · have := h x hx
            simp only [clearUp, shift] at this ⊢; split <;> split <;> omega
        · by_cases hrj : r ≤ j
          · refine ⟨i, j + 1, by omega, by omega, fun h => all _ ?_ fun x hx => ?_⟩
            · simp only [clearUp]; omega
            · have := h x hx
              simp only [clearUp, shift] at this ⊢; split <;> split <;> omega
          · refine ⟨i + 1, j, by omega, by omega, fun h => all _ ?_ fun x hx => ?_⟩
            · simp only [clearUp]; omega
            · have := h x hx
              simp only [clearUp, shift] at this ⊢; split <;> split <;> omega
      · by_cases hr : r = j + 1
        · by_cases hci : c ≤ i
          · refine ⟨i + 1, j, by omega, by omega, fun h => all _ ?_ fun x hx => ?_⟩
            · simp only [clearUp]; omega
            · have := h x hx
              simp only [clearUp, shift] at this ⊢; split <;> split <;> omega
          · refine ⟨i, j + 1, by omega, by omega, fun h => all _ ?_ fun x hx => ?_⟩
            · simp only [clearUp]; omega
            · have := h x hx
              simp only [clearUp, shift] at this ⊢; split <;> split <;> omega
        · refine ⟨shift c i, shift r j, by unfold shift; split <;> omega,
            by unfold shift; split <;> omega, fun h => all _ ?_ fun x hx => ?_⟩
          · simp only [clearUp, shift]; split <;> split <;> omega
          · have := h x hx
            simp only [clearUp, shift] at this ⊢
            split <;> split <;> split <;> split <;> omega
    obtain ⟨I', J', hI', hJ', hdown⟩ : ∃ I J, I < k + 1 - 1 ∧ J < k + 1 - 1 ∧
        ((∀ x ∈ H, clearDown i j x) → ∀ x ∈ Theory.ins (c, r) H, clearDown I J x) := by
      by_cases hc : c = i + 1
      · by_cases hr : r = j + 1
        · refine ⟨i, j, by omega, by omega, fun h => all _ ?_ fun x hx => ?_⟩
          · simp only [clearDown]; omega
          · have := h x hx
            simp only [clearDown, shift] at this ⊢; split <;> split <;> omega
        · by_cases hrj : r ≤ j
          · refine ⟨i + 1, j + 1, by omega, by omega, fun h => all _ ?_ fun x hx => ?_⟩
            · simp only [clearDown]; omega
            · have := h x hx
              simp only [clearDown, shift] at this ⊢; split <;> split <;> omega
          · refine ⟨i, j, by omega, by omega, fun h => all _ ?_ fun x hx => ?_⟩
            · simp only [clearDown]; omega
            · have := h x hx
              simp only [clearDown, shift] at this ⊢; split <;> split <;> omega
      · by_cases hr : r = j + 1
        · by_cases hci : c ≤ i
          · refine ⟨i + 1, j + 1, by omega, by omega, fun h => all _ ?_ fun x hx => ?_⟩
            · simp only [clearDown]; omega
            · have := h x hx
              simp only [clearDown, shift] at this ⊢; split <;> split <;> omega
          · refine ⟨i, j, by omega, by omega, fun h => all _ ?_ fun x hx => ?_⟩
            · simp only [clearDown]; omega
            · have := h x hx
              simp only [clearDown, shift] at this ⊢; split <;> split <;> omega
        · refine ⟨shift c i, shift r j, by unfold shift; split <;> omega,
            by unfold shift; split <;> omega, fun h => all _ ?_ fun x hx => ?_⟩
          · simp only [clearDown, shift]; split <;> split <;> omega
          · have := h x hx
            simp only [clearDown, shift] at this ⊢
            split <;> split <;> split <;> split <;> omega
    rcases h with h | h
    · exact ⟨I, hI, J, hJ, Or.inl (hup h)⟩
    · exact ⟨I', hI', J', hJ', Or.inr (hdown h)⟩

theorem shift_close {t a : ℕ} (h : a ≠ t) : shift t (close t a) = a := by
  unfold shift close
  by_cases h1 : a < t
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right (by omega)]; omega

/-- A pattern that is not blocked and has few holes comes from a smaller one. -/
theorem from_smaller {k : ℕ} {H : Finset (ℕ × ℕ)} (hk : 3 ≤ k)
    (hin : ∀ x ∈ H, x.1 < k + 1 ∧ x.2 < k + 1) (hc : H.card ≤ k + 2) (hB : ¬Blocked (k + 1) H) :
    ∃ z H', z.1 < k + 1 ∧ z.2 < k + 1 ∧ (∀ x ∈ H', x.1 < k ∧ x.2 < k) ∧ H'.card ≤ k + 1 ∧
      H = ins z H' ∧ ¬Blocked k H' := by
  classical
  have row : ∀ r < k + 1, ∃ x ∈ H, x.2 = r := fun r hr => by
    by_contra h
    push Not at h
    exact hB (Or.inl ⟨r, hr, h⟩)
  have col : ∀ c < k + 1, ∃ x ∈ H, x.1 = c := fun c hc => by
    by_contra h
    push Not at h
    exact hB (Or.inr (Or.inl ⟨c, hc, h⟩))
  have a1 := alone H (fun x => x.2) (k + 1) (fun x hx => (hin x hx).2) row
  have a2 := alone H (fun x => x.1) (k + 1) (fun x hx => (hin x hx).1) col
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
  have hcr := hin _ hH
  dsimp only at hcr
  set H' := (H.erase (c, r)).image fun x => (close c x.1, close r x.2) with hH'
  have e : H = ins (c, r) H' := by
    ext x
    simp only [ins, mem_insert, mem_image, hH', exists_exists_and_eq_and, mem_erase]
    have back : ∀ y ∈ H, y ≠ (c, r) → (shift c (close c y.1), shift r (close r y.2)) = y :=
      fun y hy hne => by
        have b2 : y.2 ≠ r := fun h => hne (hr y hy h)
        have b3 : y.1 ≠ c := fun h => hne (hcl y hy h)
        exact Prod.ext (shift_close b3) (shift_close b2)
    constructor
    · intro hx
      by_cases h : x = (c, r)
      · exact Or.inl h
      · exact Or.inr ⟨x, ⟨h, hx⟩, back x hx h⟩
    · rintro (rfl | ⟨y, ⟨h, hy⟩, rfl⟩)
      · exact hH
      · rw [back y hy h]; exact hy
  refine ⟨(c, r), H', hcr.1, hcr.2, fun x hx => ?_, ?_, e, fun h => hB ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨hne, hy⟩ := mem_erase.1 hy
    have b1 := hin y hy
    have b2 : y.2 ≠ r := fun h => hne (hr y hy h)
    have b3 : y.1 ≠ c := fun h => hne (hcl y hy h)
    simp only [close]
    constructor <;> split <;> omega
  · have h1 : H'.card ≤ (H.erase (c, r)).card := card_image_le
    rw [card_erase_of_mem hH] at h1
    omega
  · rw [e]; exact h.ins (by dsimp only; omega) (by dsimp only; omega)

/-! ### The listing, on lists of holes -/

def blockedL (k : ℕ) (h : List (ℕ × ℕ)) : Bool :=
  (List.range k).any (fun j => h.all fun x => decide (x.2 ≠ j)) ||
  (List.range k).any (fun i => h.all fun x => decide (x.1 ≠ i)) ||
  (List.range (k - 1)).any fun i => (List.range (k - 1)).any fun j =>
    (h.all fun x => decide (clearUp i j x)) || h.all fun x => decide (clearDown i j x)

theorem blockedL_iff (k : ℕ) (h : List (ℕ × ℕ)) : blockedL k h = true ↔ Blocked k h.toFinset := by
  simp only [blockedL, Blocked, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, List.mem_toFinset, or_assoc]

def insL (z : ℕ × ℕ) (h : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  z :: h.map fun x => (shift z.1 x.1, shift z.2 x.2)

theorem insL_eq (z : ℕ × ℕ) (h : List (ℕ × ℕ)) : (insL z h).toFinset = ins z h.toFinset := by
  ext x
  simp [insL, ins]

def cellsL (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun a => (List.range k).map fun b => (a, b)

theorem mem_cellsL {k : ℕ} {x : ℕ × ℕ} : x ∈ cellsL k ↔ x.1 < k ∧ x.2 < k := by
  obtain ⟨a, b⟩ := x
  simp [cellsL]

def same (g h : List (ℕ × ℕ)) : Bool := g.all (fun x => h.contains x) && h.all fun x => g.contains x

theorem same_eq {g h : List (ℕ × ℕ)} (e : same g h = true) : g.toFinset = h.toFinset := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at e
  ext x
  simp only [List.mem_toFinset]
  exact ⟨e.1 x, e.2 x⟩

/-- Keep one copy of each pattern. -/
def once : List (List (ℕ × ℕ)) → List (List (ℕ × ℕ))
  | [] => []
  | g :: L => if (once L).any (same g) then once L else g :: once L

theorem once_mem {L : List (List (ℕ × ℕ))} {g : List (ℕ × ℕ)} (hg : g ∈ L) :
    ∃ h ∈ once L, h.toFinset = g.toFinset := by
  induction L with
  | nil => simp at hg
  | cons a L ih =>
    rw [once]
    rcases List.mem_cons.1 hg with rfl | hg
    · split
      · rename_i h
        obtain ⟨b, hb, e⟩ := List.any_eq_true.1 h
        exact ⟨b, hb, (same_eq e).symm⟩
      · exact ⟨g, List.mem_cons_self, rfl⟩
    · obtain ⟨b, hb, e⟩ := ih hg
      split
      · exact ⟨b, hb, e⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, e⟩

def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

theorem filter_mem_subs {α : Type} (p : α → Bool) (l : List α) : l.filter p ∈ subs l := by
  induction l with
  | nil => simp [subs]
  | cons a l ih =>
    rw [List.filter_cons, subs, List.mem_append]
    split
    · exact Or.inr (List.mem_map_of_mem ih)
    · exact Or.inl ih

/-- The patterns of size `n + 3` that are not blocked, each once. -/
def pats : ℕ → List (List (ℕ × ℕ))
  | 0 => once ((subs (cellsL 3)).filter fun h => decide (h.length ≤ 4) && !blockedL 3 h)
  | n + 1 => once ((pats n).flatMap fun h =>
      ((cellsL (n + 4)).map fun z => insL z h).filter fun g => !blockedL (n + 4) g)

theorem pats_spec (n : ℕ) : ∀ H : Finset (ℕ × ℕ), (∀ x ∈ H, x.1 < n + 3 ∧ x.2 < n + 3) →
    H.card ≤ n + 4 → ¬Blocked (n + 3) H → ∃ h ∈ pats n, h.toFinset = H := by
  induction n with
  | zero =>
    intro H hin hc hB
    set h := (cellsL 3).filter fun x => decide (x ∈ H) with hh
    have e : h.toFinset = H := by
      ext x
      simp only [hh, List.mem_toFinset, List.mem_filter, mem_cellsL, decide_eq_true_eq]
      exact ⟨fun a => a.2, fun a => ⟨hin x a, a⟩⟩
    have nd : h.Nodup := List.Nodup.filter _ (by decide)
    have hl : h.length ≤ 4 := by
      rw [← List.toFinset_card_of_nodup nd, e]; exact hc
    have hm : h ∈ (subs (cellsL 3)).filter fun h => decide (h.length ≤ 4) && !blockedL 3 h := by
      rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff]
      exact ⟨filter_mem_subs _ _, hl, fun hb => hB (e ▸ (blockedL_iff 3 h).1 hb)⟩
    obtain ⟨g, hg, eg⟩ := once_mem hm
    exact ⟨g, hg, eg.trans e⟩
  | succ n ih =>
    intro H hin hc hB
    obtain ⟨z, H', z1, z2, hin', hc', e, hB'⟩ := from_smaller (k := n + 3) (by omega) hin hc hB
    obtain ⟨h, hh, eh⟩ := ih H' hin' hc' hB'
    have e2 : (insL z h).toFinset = H := by rw [insL_eq, eh, e]
    have hm : insL z h ∈ (pats n).flatMap fun h =>
        ((cellsL (n + 4)).map fun z => insL z h).filter fun g => !blockedL (n + 4) g := by
      rw [List.mem_flatMap]
      refine ⟨h, hh, ?_⟩
      rw [List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff]
      exact ⟨List.mem_map_of_mem (mem_cellsL.2 ⟨z1, z2⟩),
        fun hb => hB (e2 ▸ (blockedL_iff _ _).1 hb)⟩
    obtain ⟨g, hg, eg⟩ := once_mem hm
    exact ⟨g, hg, eg.trans e2⟩

/-- No exception is left at size 8. The kernel evaluates the listing. -/
theorem pats_five : (pats 5).isEmpty = true := by decide +kernel

/-- **Result 6, the count.** -/
theorem all_blocked {k : ℕ} (hk : 8 ≤ k) {H : Finset (ℕ × ℕ)} (hin : ∀ x ∈ H, x.1 < k ∧ x.2 < k)
    (hc : H.card ≤ k + 1) : Blocked k H := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n generalizing H with
  | zero =>
    by_contra hB
    obtain ⟨h, hh, -⟩ := pats_spec 5 H hin hc hB
    have := pats_five
    rw [List.isEmpty_iff] at this
    rw [this] at hh
    simp at hh
  | succ n ih =>
    by_contra hB
    obtain ⟨z, H', -, -, hin', hc', -, hB'⟩ := from_smaller (k := 8 + n) (by omega) hin hc hB
    exact hB' (ih (by omega) hin' hc')

end Theory
