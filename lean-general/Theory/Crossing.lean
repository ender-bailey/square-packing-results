import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Chains of holes that cross at most once

The part of the proof of `few_holes` that is only about cells. Cells of the `k` by `k` grid are pairs
`(column, row)`, counted from 0. `H` is the set of holes, every other cell holds a square, and `R` says that the
square in a cell is raised a little above its row. `W x y` says that the squares in the cells `x` and `y` are
separated sideways.

`RowFacts` and `RowRules` collect what is used about the rows. `RowRules.link` is Lemma 2, `RowRules.chains` gives the
chains of holes that climb from row to row, and `crossing` is the count: if the same holds for the columns, and each two
squares are separated in one of the two ways, then `h` holes with `h = k - 1 + t` need `h ≤ t²`.
-/

namespace Theory

open Finset

/-- The square in `x` is just above the line between the rows `r` and `r + 1`. -/
def Above (H : Finset (ℕ × ℕ)) (R : ℕ × ℕ → Prop) (r : ℕ) (x : ℕ × ℕ) : Prop :=
  x ∉ H ∧ (x.2 = r ∧ R x ∨ x.2 = r + 1 ∧ ¬R x)

/-- The square in `x` touches the line between the rows `r` and `r + 1`. -/
def OnLine (H : Finset (ℕ × ℕ)) (R : ℕ × ℕ → Prop) (r : ℕ) (x : ℕ × ℕ) : Prop :=
  x ∉ H ∧ (x.2 = r ∨ x.2 = r + 1 ∧ ¬R x)

/-- What the proof uses about the rows of an arrangement, apart from Lemma 1. -/
structure RowFacts (k : ℕ) (H : Finset (ℕ × ℕ)) (R : ℕ × ℕ → Prop) (W : ℕ × ℕ → ℕ × ℕ → Prop) : Prop where
  inside : ∀ x ∈ H, x.1 < k ∧ x.2 < k
  /-- The cell over a raised square is a hole or holds a raised square. -/
  raised : ∀ c r, R (c, r) → (c, r) ∉ H ∧ c < k ∧ r + 1 < k ∧ ((c, r + 1) ∈ H ∨ R (c, r + 1))
  below : ∀ c r, c + 1 < k → r < k → (c, r) ∉ H → (c + 1, r) ∉ H → W (c, r) (c + 1, r)
  above : ∀ r x y, r + 1 < k → y.1 = x.1 + 1 → y.1 < k → Above H R r x → Above H R r y → W x y

/-- `f` gives `k` squares along the line above row `r`, one from each column, each separated sideways from the next. -/
def LineChain (k : ℕ) (H : Finset (ℕ × ℕ)) (R : ℕ × ℕ → Prop) (W : ℕ × ℕ → ℕ × ℕ → Prop) (r : ℕ) (f : ℕ → ℕ × ℕ) :
    Prop :=
  r + 1 < k ∧ (∀ c < k, (f c).1 = c ∧ OnLine H R r (f c)) ∧ ∀ c, c + 1 < k → W (f c) (f (c + 1))

/-- `RowFacts` together with Lemma 1: there is no such chain. -/
structure RowRules (k : ℕ) (H : Finset (ℕ × ℕ)) (R : ℕ × ℕ → Prop) (W : ℕ × ℕ → ℕ × ℕ → Prop) : Prop
    extends RowFacts k H R W where
  chain : ∀ r f, ¬LineChain k H R W r f

/-- A chain may go from column `a` in row `r` to column `b` in row `r + 1`: the pairs of squares that it passes between
are not separated sideways. -/
def Hop (k : ℕ) (H : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℕ × ℕ → Prop) (r a b : ℕ) : Prop :=
  a = b ∨ (a < k ∧ b < k) ∧
    (∀ c, a ≤ c → c < b → (c, r + 1) ∉ H ∧ (c + 1, r) ∉ H ∧ ¬W (c, r + 1) (c + 1, r)) ∧
    ∀ c, b ≤ c → c < a → (c, r) ∉ H ∧ (c + 1, r + 1) ∉ H ∧ ¬W (c, r) (c + 1, r + 1)

/-- The square in `x`, in column `c`, ends a chain that starts in column 0. -/
def Chained (H : Finset (ℕ × ℕ)) (R : ℕ × ℕ → Prop) (W : ℕ × ℕ → ℕ × ℕ → Prop) (r : ℕ) : ℕ → ℕ × ℕ → Prop
  | 0, x => x.1 = 0 ∧ OnLine H R r x
  | c + 1, x => x.1 = c + 1 ∧ OnLine H R r x ∧ ∃ y, Chained H R W r c y ∧ W y x

variable {k : ℕ} {H : Finset (ℕ × ℕ)} {R : ℕ × ℕ → Prop} {W : ℕ × ℕ → ℕ × ℕ → Prop}

theorem Above.on {r : ℕ} {x : ℕ × ℕ} (h : Above H R r x) : OnLine H R r x :=
  ⟨h.1, h.2.imp And.left id⟩

theorem Chained.at {r c : ℕ} {x : ℕ × ℕ} (h : Chained H R W r c x) : x.1 = c ∧ OnLine H R r x := by
  cases c with
  | zero => exact h
  | succ c => exact ⟨h.1, h.2.1⟩

theorem Chained.chain {r : ℕ} : ∀ {c : ℕ} {x : ℕ × ℕ}, Chained H R W r c x → ∃ f : ℕ → ℕ × ℕ,
    (∀ d ≤ c, (f d).1 = d ∧ OnLine H R r (f d)) ∧ (∀ d < c, W (f d) (f (d + 1))) ∧ f c = x := by
  intro c
  induction c with
  | zero =>
    intro x h
    refine ⟨fun _ => x, fun d hd => ?_, fun d hd => by omega, rfl⟩
    obtain rfl : d = 0 := by omega
    exact h
  | succ c ih =>
    intro x ⟨h1, h2, y, h3, h4⟩
    obtain ⟨f, f1, f2, f3⟩ := ih h3
    refine ⟨fun d => if d = c + 1 then x else f d, fun d hd => ?_, fun d hd => ?_, by simp⟩
    · by_cases e : d = c + 1
      · subst e; simpa using ⟨h1, h2⟩
      · simpa only [e, ite_false] using f1 d (by omega)
    · have e : d ≠ c + 1 := by omega
      by_cases e' : d = c
      · subst e'; simpa [f3] using h4
      · have e2 : d + 1 ≠ c + 1 := by omega
        simpa only [e, e2, ite_false] using f2 d (by omega)

/-- The last place before `e` where `P` holds. -/
theorem last_before (P : ℕ → Prop) (e : ℕ) :
    (∃ a < e, P a ∧ ∀ c, a < c → c < e → ¬P c) ∨ ∀ c < e, ¬P c := by
  classical
  induction e with
  | zero => exact .inr fun c hc => by omega
  | succ e ih =>
    by_cases h : P e
    · exact .inl ⟨e, by omega, h, fun c h1 h2 => by omega⟩
    · have key : ∀ c, c < e + 1 → c ≠ e → c < e := fun c h1 h2 => by omega
      rcases ih with ⟨a, h1, h2, h3⟩ | h1
      · refine .inl ⟨a, by omega, h2, fun c h4 h5 => ?_⟩
        by_cases e' : c = e
        · exact e' ▸ h
        · exact h3 c h4 (key c h5 e')
      · refine .inr fun c h5 => ?_
        by_cases e' : c = e
        · exact e' ▸ h
        · exact h1 c (key c h5 e')

namespace RowRules

/-- **Lemma 2.** -/
theorem link (G : RowRules k H R W) (r : ℕ) (hr : r + 1 < k) : ∃ a b, (a, r) ∈ H ∧
    ((b, r + 1) ∈ H ∨ R (b, r + 1)) ∧ ¬R (b, r) ∧ b < k ∧ Hop k H W r a b := by
  classical
  have stepL : ∀ c, c + 1 < k → Chained H R W r c (c, r) → (c + 1, r) ∉ H → Chained H R W r (c + 1) (c + 1, r) :=
    fun c hc h h' => ⟨rfl, ⟨h', .inl rfl⟩, _, h, G.below c r hc (by omega) h.at.2.1 h'⟩
  have stepU : ∀ c x y, c + 1 < k → Chained H R W r c x → Above H R r x → y.1 = c + 1 → Above H R r y →
      Chained H R W r (c + 1) y := fun c x y hc h hx hy hy' =>
    ⟨hy, hy'.on, x, h, G.above r x y hr (by rw [hy, h.at.1]) (by omega) hx hy'⟩
  have ex : ∃ e, ¬∃ x, Chained H R W r e x := by
    refine ⟨k - 1, fun ⟨x, h⟩ => ?_⟩
    obtain ⟨f, f1, f2, -⟩ := h.chain
    exact G.chain r f ⟨hr, fun c hc => f1 c (by omega), fun c hc => f2 c (by omega)⟩
  obtain ⟨e, he, hmin⟩ : ∃ e, (¬∃ x, Chained H R W r e x) ∧ ∀ c < e, ∃ x, Chained H R W r c x :=
    ⟨Nat.find ex, Nat.find_spec ex, fun c hc => not_not.1 (Nat.find_min ex hc)⟩
  have hek : e < k := by
    by_contra h
    obtain ⟨x, hx⟩ := hmin (k - 1) (by omega)
    obtain ⟨f, f1, f2, -⟩ := hx.chain
    exact G.chain r f ⟨hr, fun c hc => f1 c (by omega), fun c hc => f2 c (by omega)⟩
  -- what it means that nothing stands just above the line
  have missing : ∀ c, (¬∃ y, y.1 = c ∧ Above H R r y) → ((c, r + 1) ∈ H ∨ R (c, r + 1)) ∧ ¬R (c, r) := by
    intro c h
    refine ⟨?_, fun h' => h ⟨(c, r), rfl, (G.raised c r h').1, .inl ⟨rfl, h'⟩⟩⟩
    by_contra h'
    rw [not_or] at h'
    exact h ⟨(c, r + 1), rfl, h'.1, .inr ⟨rfl, h'.2⟩⟩
  have cases_on : ∀ c x, Chained H R W r c x → x = (c, r) ∨ x = (c, r + 1) ∧ ¬R x := by
    intro c x h
    obtain ⟨h1, -, h2 | ⟨h2, h3⟩⟩ := h.at
    · exact .inl (Prod.ext h1 h2)
    · exact .inr ⟨Prod.ext h1 h2, h3⟩
  by_cases hL : (e, r) ∈ H
  · by_cases hU : ∃ y, y.1 = e ∧ Above H R r y
    · -- only the square above the line
      have noU : ∀ b, (∀ c, b < c → c < e → ∃ y, y.1 = c ∧ Above H R r y) → ∀ d c, c + d = e → b < c →
          ∀ y, Chained H R W r c y → ¬Above H R r y := by
        intro b hb d
        induction d with
        | zero => rintro c rfl _ y h _; exact he ⟨y, h⟩
        | succ d ih =>
          intro c hc hbc y h h'
          obtain ⟨z, z1, z2⟩ : ∃ y, y.1 = c + 1 ∧ Above H R r y := by
            by_cases q : c + 1 = e
            · rw [q]; exact hU
            · exact hb _ (by omega) (by omega)
          exact ih (c + 1) (by omega) (by omega) z (stepU c y z (by omega) h h' z1 z2) z2
      rcases last_before (fun c => ¬∃ y, y.1 = c ∧ Above H R r y) e with ⟨b, h1, h2, h3⟩ | h
      · have h3' : ∀ c, b < c → c < e → ∃ y, y.1 = c ∧ Above H R r y := fun c i j => not_not.1 (h3 c i j)
        obtain ⟨m1, m2⟩ := missing b h2
        refine ⟨e, b, hL, m1, m2, by omega, .inr ⟨⟨hek, by omega⟩, fun c i j => by omega, fun c i j => ?_⟩⟩
        obtain ⟨x, hx⟩ := hmin c j
        have nx : ¬Above H R r x := by
          rcases i.eq_or_lt with rfl | i
          · exact fun h => h2 ⟨x, hx.at.1, h⟩
          · exact noU b h3' (e - c) c (by omega) i x hx
        have xe : x = (c, r) := by
          rcases cases_on c x hx with h | ⟨h, h'⟩
          · exact h
          · exact (nx ⟨hx.at.2.1, .inr ⟨by rw [h], h'⟩⟩).elim
        subst xe
        obtain ⟨y, y1, y2⟩ : ∃ y, y.1 = c + 1 ∧ Above H R r y := by
          by_cases q : c + 1 = e
          · rw [q]; exact hU
          · exact h3' _ (by omega) (by omega)
        have far : ∀ y, Chained H R W r (c + 1) y → ¬Above H R r y :=
          noU b h3' (e - (c + 1)) (c + 1) (by omega) (by omega)
        obtain ⟨y3, ⟨y4, y5⟩ | ⟨y4, y5⟩⟩ := y2
        · have ye : y = (c + 1, r) := Prod.ext y1 y4
          subst ye
          exact (far _ (stepL c (by omega) hx y3) ⟨y3, .inl ⟨rfl, y5⟩⟩).elim
        · have ye : y = (c + 1, r + 1) := Prod.ext y1 y4
          subst ye
          exact ⟨hx.at.2.1, y3, fun w => far (c + 1, r + 1) ⟨rfl, ⟨y3, .inr ⟨rfl, y5⟩⟩, _, hx, w⟩
            ⟨y3, .inr ⟨rfl, y5⟩⟩⟩
      · -- all columns have a square just above the line
        exfalso
        have h' : ∀ c ≤ e, ∃ y, y.1 = c ∧ Above H R r y := fun c hc => by
          by_cases q : c = e
          · rw [q]; exact hU
          · exact not_not.1 (h c (by omega))
        have all : ∀ c ≤ e, ∀ y, y.1 = c → Above H R r y → Chained H R W r c y := by
          intro c
          induction c with
          | zero => intro _ y y1 y2; exact ⟨y1, y2.on⟩
          | succ c ih =>
            intro hc y y1 y2
            obtain ⟨x, x1, x2⟩ := h' c (by omega)
            exact stepU c x y (by omega) (ih (by omega) x x1 x2) x2 y1 y2
        obtain ⟨y, y1, y2⟩ := hU
        exact he ⟨y, all e le_rfl y y1 y2⟩
    · obtain ⟨m1, m2⟩ := missing e hU
      exact ⟨e, e, hL, m1, m2, hek, .inl rfl⟩
  · -- only the square below the line
    have noL : ∀ a, (∀ c, a < c → c < e → (c, r) ∉ H) → ∀ d c, c + d = e → a < c →
        ¬Chained H R W r c (c, r) := by
      intro a ha d
      induction d with
      | zero => rintro c rfl _ h; exact he ⟨_, h⟩
      | succ d ih =>
        intro c hc hac h
        refine ih (c + 1) (by omega) (by omega) (stepL c (by omega) h ?_)
        by_cases q : c + 1 = e
        · rw [q]; exact hL
        · exact ha _ (by omega) (by omega)
    rcases last_before (fun c => (c, r) ∈ H) e with ⟨a, h1, h2, h3⟩ | h
    · have key : ∀ c, a ≤ c → c < e → Chained H R W r c (c, r + 1) ∧ ¬R (c, r + 1) := fun c i j => by
        obtain ⟨x, hx⟩ := hmin c j
        rcases cases_on c x hx with h | ⟨h, h'⟩
        · subst h
          rcases i.eq_or_lt with rfl | i
          · exact (hx.at.2.1 h2).elim
          · exact (noL a h3 (e - c) c (by omega) i hx).elim
        · subst h; exact ⟨hx, h'⟩
      have full : ∀ c, a ≤ c → c < e → (c + 1, r) ∉ H := fun c i j => by
        by_cases q : c + 1 = e
        · rw [q]; exact hL
        · exact h3 _ (by omega) (by omega)
      have hU : ¬∃ y, y.1 = e ∧ Above H R r y := by
        rintro ⟨y, y1, y2⟩
        obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
        obtain ⟨k1, k2⟩ := key d (by omega) (by omega)
        exact he ⟨y, stepU d _ y hek k1 ⟨k1.at.2.1, .inr ⟨rfl, k2⟩⟩ y1 y2⟩
      obtain ⟨m1, m2⟩ := missing e hU
      refine ⟨a, e, h2, m1, m2, hek, .inr ⟨⟨by omega, hek⟩, fun c i j => ?_, fun c i j => by omega⟩⟩
      obtain ⟨k1, k2⟩ := key c i j
      exact ⟨k1.at.2.1, full c i j, fun w => noL a h3 (e - (c + 1)) (c + 1) (by omega) (by omega)
        ⟨rfl, ⟨full c i j, .inl rfl⟩, _, k1, w⟩⟩
    · exfalso
      have all : ∀ c ≤ e, Chained H R W r c (c, r) := by
        intro c
        induction c with
        | zero =>
          intro _
          refine ⟨rfl, ?_, .inl rfl⟩
          by_cases q : 0 = e
          · rw [q]; exact hL
          · exact h 0 (by omega)
        | succ c ih =>
          intro hc
          refine stepL c (by omega) (ih (by omega)) ?_
          by_cases q : c + 1 = e
          · rw [q]; exact hL
          · exact h _ (by omega)
      exact he ⟨_, all e le_rfl⟩

/-- The column in row `r` of the chain that starts in the cell `s` and moves by `st`. Below `s` it stays in its
column. -/
def walk (st : ℕ → ℕ → ℕ) (s : ℕ × ℕ) : ℕ → ℕ
  | 0 => s.1
  | r + 1 => if r + 1 ≤ s.2 then s.1 else st r (walk st s r)

theorem walk_low {st : ℕ → ℕ → ℕ} {s : ℕ × ℕ} : ∀ r ≤ s.2, walk st s r = s.1
  | 0, _ => rfl
  | r + 1, h => by simp [walk, h]

/-- **The chains.** With `h` holes, `h + 1 - k` chains climb through the grid and pass through all of them. -/
theorem chains (G : RowRules k H R W) (hk : 1 ≤ k) : ∃ (T : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℕ → ℕ),
    T.card + k = H.card + 1 ∧ (∀ x ∈ H, ∃ s ∈ T, p s x.2 = x.1) ∧
    ∀ s ∈ T, ∀ r, r + 1 < k → Hop k H W r (p s r) (p s (r + 1)) := by
  classical
  have ex : ∀ r, ∃ a b, r + 1 < k → (a, r) ∈ H ∧ ((b, r + 1) ∈ H ∨ R (b, r + 1)) ∧ ¬R (b, r) ∧ b < k ∧
      Hop k H W r a b := fun r => by
    by_cases h : r + 1 < k
    · obtain ⟨a, b, h'⟩ := G.link r h
      exact ⟨a, b, fun _ => h'⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose A B hAB using ex
  set Q := (range k ×ˢ range k).filter R with hQ
  have memQ : ∀ c r, (c, r) ∈ Q ↔ R (c, r) := fun c r => by
    simp only [hQ, mem_filter, mem_product, mem_range, and_iff_right_iff_imp]
    intro h
    have := G.raised c r h
    omega
  set E1 := (range (k - 1)).image fun r => (B r, r + 1) with hE1
  set E2 := Q.image fun x => (x.1, x.2 + 1) with hE2
  have c1 : E1.card = k - 1 := by
    rw [hE1, card_image_of_injective, card_range]
    intro a b h
    simp only [Prod.mk.injEq] at h
    omega
  have c2 : E2.card = Q.card := card_image_of_injective _ fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  have d1 : Disjoint H Q := disjoint_left.2 fun x hx hx' => (G.raised x.1 x.2 ((memQ _ _).1 hx')).1 hx
  have d2 : Disjoint E1 E2 := disjoint_left.2 fun x hx hx' => by
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hx
    obtain ⟨⟨c, r'⟩, hy, h⟩ := mem_image.1 hx'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl : r' = r := by omega
    rw [mem_range] at hr
    exact (hAB r' (by omega)).2.2.1 ((memQ _ _).1 hy)
  have sub : E1 ∪ E2 ⊆ H ∪ Q := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨r, hr, rfl⟩ := mem_image.1 hx
      rw [mem_range] at hr
      exact mem_union.2 ((hAB r (by omega)).2.1.imp id (memQ _ _).2)
    · obtain ⟨⟨c, r⟩, hy, rfl⟩ := mem_image.1 hx
      exact mem_union.2 ((G.raised c r ((memQ _ _).1 hy)).2.2.2.imp id (memQ _ _).2)
  set st : ℕ → ℕ → ℕ := fun r c => if c = A r then B r else c with hst
  refine ⟨(H ∪ Q) \ (E1 ∪ E2), walk st, ?_, ?_, ?_⟩
  · have h1 := card_sdiff_add_card_eq_card sub
    rw [card_union_of_disjoint d1, card_union_of_disjoint d2, c1, c2] at h1
    omega
  · have key : ∀ r c, (c, r) ∈ H ∪ Q → ∃ s ∈ (H ∪ Q) \ (E1 ∪ E2), walk st s r = c ∧ s.2 ≤ r := by
      intro r
      induction r with
      | zero =>
        intro c hc
        refine ⟨(c, 0), mem_sdiff.2 ⟨hc, fun h => ?_⟩, rfl, le_rfl⟩
        rcases mem_union.1 h with h | h <;> obtain ⟨y, -, h⟩ := mem_image.1 h <;>
          simp only [Prod.mk.injEq] at h <;> omega
      | succ r ih =>
        intro c hc
        by_cases h : (c, r + 1) ∈ E1 ∪ E2
        · have go : ∀ c', (c', r) ∈ H ∪ Q → st r c' = c →
              ∃ s ∈ (H ∪ Q) \ (E1 ∪ E2), walk st s (r + 1) = c ∧ s.2 ≤ r + 1 := fun c' h1 h2 => by
            obtain ⟨s, s1, s2, s3⟩ := ih c' h1
            refine ⟨s, s1, ?_, by omega⟩
            have : ¬r + 1 ≤ s.2 := by omega
            simp only [walk, this, ite_false, s2, h2]
          rcases mem_union.1 h with h | h
          · obtain ⟨r', hr, h⟩ := mem_image.1 h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, h⟩ := h
            obtain rfl : r' = r := by omega
            rw [mem_range] at hr
            exact go (A r') (mem_union_left _ (hAB r' (by omega)).1) (by simp [hst])
          · obtain ⟨⟨c', r'⟩, hy, h⟩ := mem_image.1 h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, h⟩ := h
            obtain rfl : r' = r := by omega
            have hR := G.raised c' r' ((memQ _ _).1 hy)
            refine go c' (mem_union_right _ hy) ?_
            have : c' ≠ A r' := fun e => hR.1 (e ▸ (hAB r' hR.2.2.1).1)
            simp only [hst, this, ite_false]
        · exact ⟨(c, r + 1), mem_sdiff.2 ⟨hc, h⟩, walk_low _ le_rfl, le_rfl⟩
    intro x hx
    obtain ⟨s, s1, s2, -⟩ := key x.2 x.1 (mem_union_left _ hx)
    exact ⟨s, s1, s2⟩
  · intro s _ r hr
    by_cases h : r + 1 ≤ s.2
    · rw [walk_low _ h, walk_low r (by omega)]
      exact .inl rfl
    · simp only [walk, h, ite_false]
      generalize walk st s r = c
      by_cases h' : c = A r
      · simp only [hst, h', ite_true]
        exact (hAB r hr).2.2.2.2
      · simp only [hst, h', ite_false]
        exact .inl rfl

end RowRules

/-- The cell with column and row exchanged. -/
def swapCell (x : ℕ × ℕ) : ℕ × ℕ := (x.2, x.1)

theorem mem_swapCell {H : Finset (ℕ × ℕ)} {a b : ℕ} : (a, b) ∈ H.image swapCell ↔ (b, a) ∈ H := by
  simp only [mem_image, swapCell, Prod.mk.injEq]
  exact ⟨fun ⟨x, h, h1, h2⟩ => h2 ▸ h1 ▸ h, fun h => ⟨_, h, rfl, rfl⟩⟩

/-- A sequence that is at most `r` at one place and more at another passes `r` between two neighbours. -/
theorem passes {q : ℕ → ℕ} {r : ℕ} : ∀ {d a : ℕ}, q a ≤ r → r < q (a + d) →
    ∃ c, a ≤ c ∧ c < a + d ∧ q c ≤ r ∧ r < q (c + 1) := by
  intro d
  induction d with
  | zero => intro a h1 h2; rw [add_zero] at h2; omega
  | succ d ih =>
    intro a h1 h2
    by_cases h : r < q (a + d)
    · obtain ⟨c, c1, c2, c3⟩ := ih h1 h
      exact ⟨c, c1, by omega, c3⟩
    · exact ⟨a + d, by omega, by omega, by omega, h2⟩

theorem passes_down {q : ℕ → ℕ} {r : ℕ} : ∀ {d a : ℕ}, r < q a → q (a + d) ≤ r →
    ∃ c, a ≤ c ∧ c < a + d ∧ r < q c ∧ q (c + 1) ≤ r := by
  intro d
  induction d with
  | zero => intro a h1 h2; rw [add_zero] at h2; omega
  | succ d ih =>
    intro a h1 h2
    by_cases h : q (a + d) ≤ r
    · obtain ⟨c, c1, c2, c3⟩ := ih h1 h
      exact ⟨c, c1, by omega, c3⟩
    · exact ⟨a + d, by omega, by omega, by omega, h2⟩

section Cross

variable {V : ℕ × ℕ → ℕ × ℕ → Prop}

/-- A climbing chain that is above a running chain stays above it. -/
theorem stays (K : ∀ x y, x ∉ H → y ∉ H → x ≠ y → W x y ∨ (V (swapCell x) (swapCell y) ∧ V (swapCell y) (swapCell x)))
    {p q : ℕ → ℕ} (hp : ∀ r, r + 1 < k → Hop k H W r (p r) (p (r + 1)))
    (hq : ∀ c, c + 1 < k → Hop k (H.image swapCell) V c (q c) (q (c + 1))) {r : ℕ} (hr : r + 1 < k)
    (h : q (p r) ≤ r) : q (p (r + 1)) ≤ r := by
  by_contra hc
  rw [not_le] at hc
  rcases hp r hr with e | ⟨⟨a1, b1⟩, h1, h2⟩
  · rw [← e] at hc; omega
  rcases lt_trichotomy (p r) (p (r + 1)) with l | l | l
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt l
    rw [add_assoc] at hd
    rw [hd] at hc
    obtain ⟨c, c1, c2, c3, c4⟩ := passes h hc
    obtain ⟨u1, u2, u3⟩ := h1 c c1 (by omega)
    rcases hq c (by omega) with e | ⟨-, h3, -⟩
    · omega
    · obtain ⟨-, -, u4⟩ := h3 r c3 c4
      rcases K _ _ u1 u2 (by simp) with w | w
      · exact u3 w
      · exact u4 w.2
  · rw [← l] at hc; omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt l
    rw [add_assoc] at hd
    rw [hd] at h
    obtain ⟨c, c1, c2, c3, c4⟩ := passes_down hc h
    obtain ⟨u1, u2, u3⟩ := h2 c c1 (by omega)
    rcases hq c (by omega) with e | ⟨-, -, h3⟩
    · omega
    · obtain ⟨-, -, u4⟩ := h3 r c4 c3
      rcases K _ _ u1 u2 (by simp) with w | w
      · exact u3 w
      · exact u4 w.1

/-- **Lemma 3.** A climbing chain and a running chain share at most one cell. -/
theorem meet_once (K : ∀ x y, x ∉ H → y ∉ H → x ≠ y → W x y ∨
      (V (swapCell x) (swapCell y) ∧ V (swapCell y) (swapCell x)))
    {p q : ℕ → ℕ} (hp : ∀ r, r + 1 < k → Hop k H W r (p r) (p (r + 1)))
    (hq : ∀ c, c + 1 < k → Hop k (H.image swapCell) V c (q c) (q (c + 1))) {r s : ℕ} (hs : s < k) (hrs : r < s)
    (h1 : q (p r) = r) (h2 : q (p s) = s) : False := by
  have key : ∀ d, r + d + 1 ≤ s → q (p (r + d)) ≤ r + d := by
    intro d
    induction d with
    | zero => intro _; exact h1.le
    | succ d ih => intro h; exact (stays K hp hq (by omega) (ih (by omega))).trans (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hrs
  have := stays K hp hq hs (key d (by omega))
  omega

/-- **The count.** An arrangement in which neither the rows nor the columns have a blocking chain, with `h` holes, has
`h ≤ (h + 1 - k)²`. -/
theorem crossing {S : ℕ × ℕ → Prop} (hk : 1 ≤ k) (G : RowRules k H R W) (G' : RowRules k (H.image swapCell) S V)
    (K : ∀ x y, x ∉ H → y ∉ H → x ≠ y → W x y ∨ (V (swapCell x) (swapCell y) ∧ V (swapCell y) (swapCell x))) :
    ∃ t, H.card + 1 = k + t ∧ H.card ≤ t ^ 2 := by
  classical
  obtain ⟨T, p, t1, t2, t3⟩ := G.chains hk
  obtain ⟨T', q, u1, u2, u3⟩ := G'.chains hk
  have hc : (H.image swapCell).card = H.card := card_image_of_injective _ fun a b h => by
    simp only [swapCell, Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  rw [hc] at u1
  refine ⟨T.card, by omega, ?_⟩
  have ex : ∀ x : ℕ × ℕ, ∃ s s', x ∈ H → s ∈ T ∧ s' ∈ T' ∧ p s x.2 = x.1 ∧ q s' x.1 = x.2 := fun x => by
    by_cases hx : x ∈ H
    · obtain ⟨s, s1, s2⟩ := t2 x hx
      obtain ⟨s', s3, s4⟩ := u2 (swapCell x) (mem_image_of_mem _ hx)
      exact ⟨s, s', fun _ => ⟨s1, s3, s2, s4⟩⟩
    · exact ⟨x, x, fun h => absurd h hx⟩
  choose f g hfg using ex
  have h := card_le_card_of_injOn (s := H) (t := T ×ˢ T') (fun x => (f x, g x))
    (fun x hx => mem_product.2 ⟨(hfg x hx).1, (hfg x hx).2.1⟩) fun x hx y hy hxy => ?_
  · rw [card_product, show T'.card = T.card by omega, ← sq] at h
    exact h
  · simp only [Prod.mk.injEq] at hxy
    obtain ⟨x1, x2, x3, x4⟩ := hfg x hx
    obtain ⟨-, -, y3, y4⟩ := hfg y hy
    rw [← hxy.1] at y3
    rw [← hxy.2] at y4
    have a := (G.inside x hx).2
    have b := (G.inside y hy).2
    rcases lt_trichotomy x.2 y.2 with l | l | l
    · exact (meet_once K (t3 _ x1) (u3 _ x2) b l (by rw [x3, x4]) (by rw [y3, y4])).elim
    · exact Prod.ext (by rw [← x3, ← y3, l]) l
    · exact (meet_once K (t3 _ x1) (u3 _ x2) a l (by rw [y3, y4]) (by rw [x3, x4])).elim

/-- The same without Lemma 1: if there are fewer holes, then the rows or the columns have a chain. -/
theorem exists_line_chain {S : ℕ × ℕ → Prop} (hk : 1 ≤ k) (G : RowFacts k H R W)
    (G' : RowFacts k (H.image swapCell) S V) (K : ∀ x y, x ∉ H → y ∉ H → x ≠ y →
      W x y ∨ (V (swapCell x) (swapCell y) ∧ V (swapCell y) (swapCell x)))
    (h : ∀ t, H.card + 1 = k + t → t ^ 2 < H.card) :
    (∃ r f, LineChain k H R W r f) ∨ ∃ r f, LineChain k (H.image swapCell) S V r f := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨t, t1, t2⟩ := crossing hk ⟨G, fun r f h => hc.1 ⟨r, f, h⟩⟩ ⟨G', fun r f h => hc.2 ⟨r, f, h⟩⟩ K
  exact absurd (h t t1) (not_lt.2 t2)

end Cross

end Theory
