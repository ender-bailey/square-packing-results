import Theory.FewestHoles

/-!
# With a fixed number of extra holes the gain is of order `k`

`more_holes`: let `m ≥ 1` and `k > m² + m + 1`. If `k² - k - m` unit squares, each within `ε` of upright up to quarter
turns, fit in side `L`, and `2 k ε ≤ 1`, then `L ≥ k - 4 (m + 1) (k - 1) ε²`.

`few_holes` has a chain of `k` squares along the line between two rows. Such a chain may change between the two rows
many times. Here it is replaced by one that changes at most twice for each hole of the lower row (`tidy`). Some row is full,
which is a chain without any change, or every row has a hole, and then no row has more than `m + 1`. Each change costs
at most `2 (k - 1) ε²` (`few_changes`).
-/

namespace Theory

open Sq26 Finset

/-! ## Changing rows only when a hole forces it -/

/-- The square in `x` counts for the lower side (`false`) or the upper side (`true`) of the line above row `r`. A raised
square of row `r` counts for both. -/
def OnSide (H : Finset (ℕ × ℕ)) (R : ℕ × ℕ → Prop) (r : ℕ) : Bool → ℕ × ℕ → Prop
  | false, x => x ∉ H ∧ x.2 = r
  | true, x => Above H R r x

/-- The square in `x`, in column `c`, ends a chain from column 0 that ends on side `b` and changes sides at most `j`
times. -/
def Run (H : Finset (ℕ × ℕ)) (R : ℕ × ℕ → Prop) (W : ℕ × ℕ → ℕ × ℕ → Prop) (r : ℕ) : ℕ → Bool → ℕ → ℕ × ℕ → Prop
  | 0, b, _, x => x.1 = 0 ∧ OnSide H R r b x
  | c + 1, b, j, x => x.1 = c + 1 ∧ OnSide H R r b x ∧
      ∃ y, W y x ∧ (Run H R W r c b j y ∨ ∃ i, j = i + 1 ∧ Run H R W r c (!b) i y)

variable {k : ℕ} {H : Finset (ℕ × ℕ)} {R : ℕ × ℕ → Prop} {W : ℕ × ℕ → ℕ × ℕ → Prop}

theorem other_side {b s : Bool} (h : b ≠ s) : b = !s := by
  cases b <;> cases s <;> simp at h ⊢

theorem OnLine.side {r : ℕ} {x : ℕ × ℕ} (h : OnLine H R r x) : ∃ b, OnSide H R r b x := by
  obtain ⟨h1, h2 | h2⟩ := h
  · exact ⟨false, h1, h2⟩
  · exact ⟨true, h1, .inr h2⟩

theorem OnSide.mem {r : ℕ} {b : Bool} {x : ℕ × ℕ} (h : OnSide H R r b x) : x ∉ H ∧ x.2 ≤ r + 1 := by
  cases b with
  | false => exact ⟨h.1, h.2.le.trans (Nat.le_succ r)⟩
  | true =>
    refine ⟨h.1, ?_⟩
    rcases h.2 with h | h <;> omega

theorem Run.at {r c j : ℕ} {b : Bool} {x : ℕ × ℕ} (h : Run H R W r c b j x) : x.1 = c ∧ OnSide H R r b x := by
  cases c with
  | zero => exact h
  | succ c => exact ⟨h.1, h.2.1⟩

/-- The squares of the chain, the side of each and the number of changes. -/
theorem Run.squares {r : ℕ} : ∀ {c j : ℕ} {b : Bool} {x : ℕ × ℕ}, Run H R W r c b j x →
    ∃ (f : ℕ → ℕ × ℕ) (l : ℕ → Bool), (∀ d ≤ c, (f d).1 = d ∧ OnSide H R r (l d) (f d)) ∧
      (∀ d < c, W (f d) (f (d + 1))) ∧ (∑ d ∈ range c, if l (d + 1) = l d then 0 else 1) ≤ j ∧ f c = x ∧ l c = b := by
  intro c
  induction c with
  | zero =>
    intro j b x h
    refine ⟨fun _ => x, fun _ => b, fun d hd => ?_, fun d hd => by omega, by simp, rfl, rfl⟩
    obtain rfl : d = 0 := by omega
    exact h
  | succ c ih =>
    intro j b x ⟨h1, h2, y, h3, h4⟩
    have key : ∃ b' i, Run H R W r c b' i y ∧ i + (if b = b' then 0 else 1) ≤ j := by
      rcases h4 with h | ⟨i, rfl, h⟩
      · exact ⟨b, j, h, by simp⟩
      · exact ⟨!b, i, h, by simp⟩
    obtain ⟨b', i, h5, h6⟩ := key
    obtain ⟨f, l, f1, f2, f3, f4, f5⟩ := ih h5
    refine ⟨fun d => if d = c + 1 then x else f d, fun d => if d = c + 1 then b else l d, fun d hd => ?_,
      fun d hd => ?_, ?_, by simp, by simp⟩
    · by_cases e : d = c + 1
      · subst e; simpa using ⟨h1, h2⟩
      · simpa only [e, ite_false] using f1 d (by omega)
    · have e : d ≠ c + 1 := by omega
      by_cases e' : d = c
      · subst e'; simpa [f4] using h3
      · have e2 : d + 1 ≠ c + 1 := by omega
        simpa only [e, e2, ite_false] using f2 d (by omega)
    · rw [sum_range_succ]
      have e : c ≠ c + 1 := by omega
      simp only [ite_true, e, ite_false, f5]
      refine le_trans (Nat.add_le_add_right (le_of_eq_of_le (sum_congr rfl fun d hd => ?_) f3) _) h6
      rw [mem_range] at hd
      have e1 : d + 1 ≠ c + 1 := by omega
      have e2 : d ≠ c + 1 := by omega
      simp only [e1, e2, ite_false]

/-- The number of holes in row `r` up to column `c`. -/
def holesTo (H : Finset (ℕ × ℕ)) (r c : ℕ) : ℕ := (H.filter fun x => x.2 = r ∧ x.1 ≤ c).card

theorem holesTo_mono (H : Finset (ℕ × ℕ)) (r c : ℕ) : holesTo H r c ≤ holesTo H r (c + 1) :=
  card_le_card fun x hx => by
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1, by omega⟩

theorem holesTo_lt {r c : ℕ} (h : (c + 1, r) ∈ H) : holesTo H r c + 1 ≤ holesTo H r (c + 1) := by
  refine card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
  · rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1, by omega⟩
  · have := hs (mem_filter.2 ⟨h, rfl, le_rfl⟩)
    rw [mem_filter] at this
    omega

/-- How many changes are needed to reach side `b` of column `c`, when the last gap was on the other side. -/
def Few (H : Finset (ℕ × ℕ)) (r c : ℕ) : Bool → ℕ → Prop
  | false, j => j ≤ 2 * holesTo H r c
  | true, j => j + 1 ≤ 2 * holesTo H r c

theorem Few.succ {r c j : ℕ} {b : Bool} (h : Few H r c b j) : Few H r (c + 1) b j := by
  have := holesTo_mono H r c
  cases b <;> simp only [Few] at h ⊢ <;> omega

/-- **Tidying a chain.** Wherever a chain can go, one goes that changes sides at most twice for each hole in row `r`. -/
theorem tidy (G : RowFacts k H R W) {r : ℕ} (hr : r + 1 < k) : ∀ c < k, ∀ z, Chained H R W r c z →
    (∀ b, (∃ x, x.1 = c ∧ OnSide H R r b x) ∧ ∀ x, x.1 = c → OnSide H R r b x → Run H R W r c b 0 x) ∨
    ∃ b j, Few H r c b j ∧ (∃ x, x.1 = c ∧ OnSide H R r b x) ∧
      (∀ x, x.1 = c → OnSide H R r b x → Run H R W r c b j x) ∧
      ∀ x, Chained H R W r c x → OnSide H R r (!b) x → Run H R W r c (!b) (j + 1) x := by
  classical
  have only : ∀ b x y, x.1 = y.1 → OnSide H R r b x → OnSide H R r b y → x = y := by
    rintro (_ | _) ⟨x, x'⟩ ⟨y, y'⟩ h1 h2 h3 <;> dsimp only at h1 <;> subst h1
    · exact Prod.ext rfl (h2.2.trans h3.2.symm)
    · have no : ∀ {a b}, Above H R r (x, a) → Above H R r (x, b) → a = r → b = r + 1 → False := by
        rintro a b ha ⟨hb, hb'⟩ rfl rfl
        have h4 : R (x, a) := by
          rcases ha.2 with h | h
          · exact h.2
          · have := h.1; dsimp only at this; omega
        have h5 : ¬R (x, a + 1) := by
          rcases hb' with h | h
          · have := h.1; dsimp only at this; omega
          · exact h.2
        rcases (G.raised x a h4).2.2.2 with h | h
        · exact hb h
        · exact h5 h
      have a1 : x' = r ∨ x' = r + 1 := h2.2.imp And.left And.left
      have a2 : y' = r ∨ y' = r + 1 := h3.2.imp And.left And.left
      rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
      · rw [a1, a2]
      · exact (no h2 h3 a1 a2).elim
      · exact (no h3 h2 a2 a1).elim
      · rw [a1, a2]
  have hole : ∀ c, (¬∃ x, x.1 = c ∧ OnSide H R r false x) → (c, r) ∈ H := fun c h => by
    by_contra h'
    exact h ⟨(c, r), rfl, h', rfl⟩
  have stay : ∀ c b j x y, c + 1 < k → Run H R W r c b j y → x.1 = c + 1 → OnSide H R r b x →
      Run H R W r (c + 1) b j x := by
    rintro c b j x y hc h h1 h2
    refine ⟨h1, h2, y, ?_, .inl h⟩
    obtain ⟨h3, h4⟩ := h.at
    cases b with
    | false =>
      have e1 : x = (c + 1, r) := Prod.ext h1 h2.2
      have e2 : y = (c, r) := Prod.ext h3 h4.2
      subst e1 e2
      exact G.below c r hc (by omega) h4.1 h2.1
    | true => exact G.above r y x hr (by omega) (by omega) h4 h2
  -- the first gap
  have first : ∀ c, (∀ b x, x.1 = c → OnSide H R r b x → Run H R W r c b 0 x) →
      ((¬∃ x, x.1 = c ∧ OnSide H R r false x) → 1 ≤ holesTo H r c) → (∃ b x, x.1 = c ∧ OnSide H R r b x) →
      (∀ b, (∃ x, x.1 = c ∧ OnSide H R r b x) ∧ ∀ x, x.1 = c → OnSide H R r b x → Run H R W r c b 0 x) ∨
      ∃ b j, Few H r c b j ∧ (∃ x, x.1 = c ∧ OnSide H R r b x) ∧
        (∀ x, x.1 = c → OnSide H R r b x → Run H R W r c b j x) ∧
        ∀ x, Chained H R W r c x → OnSide H R r (!b) x → Run H R W r c (!b) (j + 1) x := by
    intro c h1 h2 h3
    by_cases a : ∃ x, x.1 = c ∧ OnSide H R r false x
    · by_cases b : ∃ x, x.1 = c ∧ OnSide H R r true x
      · exact .inl fun s => ⟨by cases s <;> assumption, h1 s⟩
      · exact .inr ⟨false, 0, Nat.zero_le _, a, h1 false, fun x hx hx' => (b ⟨x, hx.at.1, hx'⟩).elim⟩
    · obtain ⟨b, x, h4, h5⟩ := h3
      cases b with
      | false => exact (a ⟨x, h4, h5⟩).elim
      | true =>
        refine .inr ⟨true, 0, ?_, ⟨x, h4, h5⟩, h1 true, fun x hx hx' => (a ⟨x, hx.at.1, hx'⟩).elim⟩
        have := h2 a
        simp only [Few]; omega
  intro c
  induction c with
  | zero =>
    intro _ z hz
    obtain ⟨b, hb⟩ := hz.at.2.side
    exact first 0 (fun b x h1 h2 => ⟨h1, h2⟩)
      (fun h => card_pos.2 ⟨(0, r), mem_filter.2 ⟨hole 0 h, rfl, le_rfl⟩⟩) ⟨b, z, hz.1, hb⟩
  | succ c ih =>
    intro hc z hz
    obtain ⟨b, hb⟩ := hz.at.2.side
    obtain ⟨y, hy, -⟩ := hz.2.2
    rcases ih (by omega) y hy with A | ⟨s, j, h1, ⟨u, h2, h2'⟩, h3, h4⟩
    · exact first (c + 1) (fun b x h1 h2 => by
        obtain ⟨⟨u, u1, u2⟩, h⟩ := A b
        exact stay c b 0 x u hc (h u u1 u2) h1 h2)
        (fun h => by have := holesTo_lt (hole _ h); omega) ⟨b, z, hz.1, hb⟩
    · have other : ∀ x, Chained H R W r (c + 1) x → OnSide H R r (!s) x → Run H R W r (c + 1) (!s) (j + 1) x := by
        rintro x ⟨x1, -, y, y1, y2⟩ x3
        obtain ⟨b, hb⟩ := y1.at.2.side
        by_cases e : b = s
        · subst e
          exact ⟨x1, x3, y, y2, .inr ⟨j, rfl, by rw [Bool.not_not]; exact h3 y y1.at.1 hb⟩⟩
        · obtain rfl := other_side e
          exact ⟨x1, x3, y, y2, .inl (h4 y y1 hb)⟩
      by_cases hs : ∃ x, x.1 = c + 1 ∧ OnSide H R r s x
      · exact .inr ⟨s, j, h1.succ, hs, fun x x1 x2 => stay c s j x u hc (h3 u h2 h2') x1 x2, other⟩
      · -- a gap on side `s`: the chain has to change
        have hb' : OnSide H R r (!s) z := by
          obtain rfl := other_side fun e : b = s => hs ⟨z, hz.1, e ▸ hb⟩
          exact hb
        refine .inr ⟨!s, j + 1, ?_, ⟨z, hz.1, hb'⟩, fun x x1 x2 => ?_, fun x x1 x2 => ?_⟩
        · cases s with
          | false =>
            have := holesTo_lt (hole _ hs)
            simp only [Few, Bool.not_false] at h1 ⊢; omega
          | true =>
            have := holesTo_mono H r c
            simp only [Few, Bool.not_true] at h1 ⊢; omega
        · rw [only _ x z (x1.trans hz.1.symm) x2 hb']
          exact other z hz hb'
        · rw [Bool.not_not] at x2
          exact (hs ⟨x, x1.at.1, x2⟩).elim

/-- A chain of cells can be exchanged for one that changes sides at most twice for each hole in row `r`. -/
theorem LineChain.tidy (G : RowFacts k H R W) {r : ℕ} {f : ℕ → ℕ × ℕ} (hf : LineChain k H R W r f) :
    ∃ (g : ℕ → ℕ × ℕ) (l : ℕ → Bool), (∀ c < k, (g c).1 = c ∧ OnSide H R r (l c) (g c)) ∧
      (∀ c, c + 1 < k → W (g c) (g (c + 1))) ∧
      (∑ c ∈ range (k - 1), if l (c + 1) = l c then 0 else 1) ≤ 2 * (H.filter fun x => x.2 = r).card := by
  obtain ⟨hr, h1, h2⟩ := hf
  have ch : ∀ c < k, Chained H R W r c (f c) := by
    intro c
    induction c with
    | zero => exact h1 0
    | succ c ih => exact fun hc => ⟨(h1 _ hc).1, (h1 _ hc).2, f c, ih (by omega), h2 c hc⟩
  have few : holesTo H r (k - 1) ≤ (H.filter fun x => x.2 = r).card := card_le_card fun x hx => by
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  have key : ∃ b j x, j ≤ 2 * (H.filter fun x => x.2 = r).card ∧ Run H R W r (k - 1) b j x := by
    rcases Theory.tidy G hr (k - 1) (by omega) _ (ch _ (by omega)) with A | ⟨b, j, a1, ⟨x, a2, a3⟩, a4, -⟩
    · obtain ⟨⟨x, x1, x2⟩, h⟩ := A true
      exact ⟨true, 0, x, Nat.zero_le _, h x x1 x2⟩
    · refine ⟨b, j, x, ?_, a4 x a2 a3⟩
      cases b <;> simp only [Few] at a1 <;> omega
  obtain ⟨b, j, x, k1, k2⟩ := key
  obtain ⟨g, l, g1, g2, g3, -, -⟩ := k2.squares
  exact ⟨g, l, fun c hc => g1 c (by omega), fun c hc => g2 c (by omega), g3.trans k1⟩

/-! ## What a change costs -/

section Cost

variable {n : ℕ} {L ε h : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} {C D : Fin n → ℕ} {S R : Fin n → Prop}

/-- The squares `σ 0, …, σ m` reach from wall to wall, each separated sideways from the next one on its right. The
height of `σ q` is close to `cen q`. Only changes of `cen` cost something. -/
theorem few_changes {m : ℕ} (hε' : ε ≤ 1 / 8) (P : IsPacking n L p θ) (hθ : ∀ i, |θ i| ≤ ε)
    {σ : ℕ → Fin n} {cen : ℕ → ℝ} (hc : ∀ q ≤ m, |(p (σ q)).2 - cen q| ≤ 1 / 2 - 3 / 4 * ε)
    (hy : ∀ q < m, |(p (σ q)).2 - (p (σ (q + 1))).2| ≤ 2) (hx : ∀ q < m, (p (σ q)).1 < (p (σ (q + 1))).1)
    (hW : ∀ q < m, Side ε (p (σ q)) (p (σ (q + 1))) (θ (σ q)) (θ (σ (q + 1)))) :
    m + 1 - ε * ∑ q ∈ range m, |cen (q + 1) - cen q| ≤ L := by
  obtain ⟨r, hr⟩ := chain_steps hε' hy hx hW
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = 1 / 2 - 3 / 4 * ε := ⟨_, rfl⟩
  rw [← hlam] at hc hr
  obtain ⟨r', hr'⟩ : ∃ r' : ℕ → ℝ, r' = fun q => if q = 0 then 0 else r (q - 1) := ⟨_, rfl⟩
  have r0 : r' 0 = 0 := by simp [hr']
  have rs : ∀ q, r' (q + 1) = r q := fun q => by simp [hr']
  have w0 := wall_width hε' (hθ (σ 0))
  have wm := wall_width hε' (hθ (σ m))
  rw [← hlam] at w0 wm
  have main : ∀ q ≤ m, q + 1 / 2 + lam * |Real.sin (θ (σ q)) - r' q| - ((p (σ q)).2 - cen q) * r' q -
      ε * ∑ j ∈ range q, |cen (j + 1) - cen j| ≤ (p (σ q)).1 := by
    intro q
    induction q with
    | zero =>
      intro _
      have := (wall (P.inside (σ 0))).1
      rw [r0, sub_zero, range_zero, sum_empty]
      push_cast
      linarith
    | succ q ih =>
      intro hq
      have a := ih (by omega)
      obtain ⟨b1, b2, b3⟩ := hr q hq
      have c := link (a := r' q) (hc q (by omega)) b1
      have d : (cen (q + 1) - cen q) * r q ≤ |cen (q + 1) - cen q| * ε := by
        have := mul_le_mul_of_nonneg_left b2 (abs_nonneg (cen (q + 1) - cen q))
        rw [← abs_mul] at this
        linarith [le_abs_self ((cen (q + 1) - cen q) * r q)]
      rw [rs, sum_range_succ]
      push_cast
      linarith
  have a := main m le_rfl
  have b := link (a := r' m) (t := Real.sin (θ (σ m))) (t' := 0) (b := 0) (hc m le_rfl) (.inr rfl)
  simp only [sub_zero, zero_sub, abs_neg, abs_zero, mul_zero] at b
  have := (wall (P.inside (σ m))).2.1
  linarith

/-- A row without a hole. -/
theorem full_row (hk : 1 ≤ k) (ε0 : 0 < ε) (hε' : ε ≤ 1 / 8) (A : Rows k L ε h p θ C D S R) {r : ℕ} (hr : r < k)
    (hf : ∀ c < k, (c, r) ∉ empties k fun i => (C i, D i)) : k ≤ L := by
  have F := row_facts ε0 hε' A
  obtain ⟨σ, hσ⟩ := chain_squares (f := fun c => (c, r)) hk fun c hc => ⟨rfl, hf c hc, hr⟩
  obtain ⟨P, hθ, SX, SY⟩ := A
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have row : ∀ c < m + 1, D (σ c) = r := fun c hc => by
    have := (hσ c hc).1
    simp only [Prod.mk.injEq] at this
    exact this.2
  have := few_changes (m := m) (σ := σ) (cen := fun _ => r * (1 - 2 * ε) + (1 - 2 * ε) / 2 + 1 / 2) hε' P hθ
    (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
    fun q hq => F.below q r (by omega) hr (hf _ (by omega)) (hf _ (by omega)) _ _ (hσ q (by omega)).1
      (hσ (q + 1) (by omega)).1
  · simp only [sub_self, abs_zero, sum_const_zero, mul_zero, sub_zero] at this
    push_cast
    exact this
  · have := SY.row (σ q)
    rw [row q (by omega)] at this
    rw [abs_le]
    constructor <;> linarith
  · have := SY.same ((row q (by omega)).trans (row (q + 1) (by omega)).symm)
    simp only [sub_sub_sub_cancel_right] at this
    linarith
  · have := (SX.next (i := σ q) (j := σ (q + 1)) (by linarith)
      (by rw [(hσ q (by omega)).2, (hσ (q + 1) (by omega)).2])).1
    linarith

/-- A chain along the line above row `r`: the side is at least `k` less `2 h ε` for each hole in row `r`. -/
theorem tidy_side (hk : 1 ≤ k) (ε0 : 0 < ε) (hε' : ε ≤ 1 / 8) (A : Rows k L ε h p θ C D S R)
    (h0 : 0 ≤ h) (h1 : h ≤ 1 - 2 * ε) {r : ℕ} {f : ℕ → ℕ × ℕ}
    (hf : Facts k ε p θ C D R fun k H R W => LineChain k H R W r f) :
    k - 2 * ((empties k fun i => (C i, D i)).filter fun x => x.2 = r).card * h * ε ≤ L := by
  have F := row_facts ε0 hε' A
  have hr := hf.1
  obtain ⟨g, l, g1, g2, g3⟩ := hf.tidy F
  obtain ⟨σ, hσ⟩ := chain_squares hk (f := g) fun c hc => by
    obtain ⟨a, b⟩ := g1 c hc
    exact ⟨a, b.mem.1, by have := b.mem.2; omega⟩
  obtain ⟨P, hθ, SX, SY⟩ := A
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨cen, hcen⟩ : ∃ cen : ℕ → ℝ, cen = fun q => r * (1 - 2 * ε) + (1 - 2 * ε) / 2 + 1 / 2 +
    if l q then h else 0 := ⟨_, rfl⟩
  have near : ∀ q ≤ m, |(p (σ q)).2 - cen q| ≤ 1 / 2 - 3 / 4 * ε := fun q hq => by
    obtain ⟨-, b⟩ := g1 q (by omega)
    rw [← (hσ q (by omega)).1] at b
    have row := SY.row (σ q)
    have cq : cen q = r * (1 - 2 * ε) + (1 - 2 * ε) / 2 + 1 / 2 + if l q then h else 0 := by rw [hcen]
    rw [cq, abs_le]
    cases e : l q with
    | false =>
      rw [e] at b
      rw [show D (σ q) = r from b.2] at row
      simp only [Bool.false_eq_true, ite_false]
      constructor <;> linarith
    | true =>
      rw [e] at b
      simp only [ite_true]
      rcases b.2 with ⟨b1, i, b2, b3⟩ | ⟨b1, b2⟩
      · simp only [Prod.mk.injEq] at b2
        rw [cell_inj ε0 hε' P hθ SX SY b2.1 b2.2] at b3
        have := (SY.up _ b3).2
        rw [show D (σ q) = r from b1] at row this
        constructor <;> linarith
      · have := SY.whole _ fun h => b2 ⟨_, rfl, h⟩
        rw [show D (σ q) = r + 1 from b1] at row this
        push_cast at row this
        constructor <;> linarith
  have change : ∀ q, |cen (q + 1) - cen q| = h * (if l (q + 1) = l q then 0 else 1 : ℕ) := fun q => by
    rw [hcen]
    dsimp only
    cases l q <;> cases l (q + 1) <;> simp [abs_of_nonneg h0]
  have := few_changes (m := m) (σ := σ) (cen := cen) hε' P hθ near (fun q hq => ?_) (fun q hq => ?_)
    fun q hq => g2 q (by omega) _ _ (hσ q (by omega)).1 (hσ (q + 1) (by omega)).1
  · simp only [change] at this
    rw [← mul_sum, ← Nat.cast_sum] at this
    have g4 : ((∑ q ∈ range m, if l (q + 1) = l q then 0 else 1 : ℕ) : ℝ) ≤
        (2 * ((empties (m + 1) fun i => (C i, D i)).filter fun x => x.2 = r).card : ℕ) := by exact_mod_cast g3
    have g5 := mul_le_mul_of_nonneg_left g4 (mul_nonneg ε0.le h0)
    push_cast at g5 this ⊢
    linarith
  · have a := abs_le.1 (near q hq.le)
    have b := abs_le.1 (near (q + 1) hq)
    have c := change q
    have d : |cen (q + 1) - cen q| ≤ 1 := by
      rw [c]
      split <;> push_cast <;> linarith
    have d := abs_le.1 d
    rw [abs_le]
    constructor <;> linarith
  · have := (SX.next (i := σ q) (j := σ (q + 1)) (by linarith)
      (by rw [(hσ q (by omega)).2, (hσ (q + 1) (by omega)).2])).1
    linarith

end Cost

/-! ## The theorem -/

/-- If every row has a hole, then no row has many. -/
theorem row_holes {k t : ℕ} {H : Finset (ℕ × ℕ)} (hH : H.card = k + t) (hr : ∀ r < k, ∃ c, (c, r) ∈ H) {r : ℕ}
    (h : r < k) : (H.filter fun x => x.2 = r).card ≤ t + 1 := by
  have h1 := card_filter_add_card_filter_not (s := H) fun x => x.2 = r
  have h2 : ((range k).erase r).card ≤ (H.filter fun x => ¬x.2 = r).card :=
    card_le_card_of_surjOn (fun x => x.2) fun s hs => by
      simp only [coe_erase, coe_range, Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff] at hs
      obtain ⟨c, hc⟩ := hr s hs.1
      exact ⟨(c, s), by simpa using ⟨hc, hs.2⟩, rfl⟩
  rw [card_erase_of_mem (mem_range.2 h), card_range] at h2
  omega

theorem more_holes_aux {n k m : ℕ} (h1 : 1 ≤ m) (hn : n + k + m = k ^ 2) (hm : m ^ 2 + m + 1 < k) {L ε : ℝ}
    (ε0 : 0 < ε) (hkε : 2 * (k : ℝ) * ε ≤ 1) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hθ : ∀ i, |θ i| ≤ ε) : k - 4 * (m + 1) * (k - 1) * ε ^ 2 ≤ L := by
  have hk : 4 ≤ k := by nlinarith
  have k4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (0 : ℝ) ≤ k - 1 := by linarith
  have pos : 0 ≤ 4 * ((m : ℝ) + 1) * (k - 1) * ε ^ 2 := by positivity
  have hε' : ε ≤ 1 / 8 := by nlinarith
  rcases le_or_gt (k : ℝ) L with hL | hL
  · linarith
  obtain ⟨p, θ, C, D, S, R, r, f, A, card, F⟩ := exists_chain h1 hn hm ε0 hkε hL P hθ
  by_cases full : ∃ r < k, ∀ c < k, (c, r) ∉ empties k fun i => (C i, D i)
  · obtain ⟨r, hr, h⟩ := full
    exact absurd (full_row (by omega) ε0 hε' A hr h) (not_le.2 hL)
  push Not at full
  have h2 := row_holes card (fun r hr => (full r hr).imp fun _ => And.right) (r := r) (by have := F.1; omega)
  have h3 := tidy_side (by omega) ε0 hε' A (by positivity) (by linarith) F
  have h4 : (((empties k fun i => (C i, D i)).filter fun x => x.2 = r).card : ℝ) ≤ m + 1 := by exact_mod_cast h2
  have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 4 * ((k : ℝ) - 1) * ε ^ 2)
  linarith

/-- **A fixed number of extra holes.** If `k² - k - m` unit squares, each within `ε` of upright up to quarter turns, fit
in side `L`, where `m ≥ 1`, `k > m² + m + 1` and `2 k ε ≤ 1`, then `L ≥ k - 4 (m + 1) (k - 1) ε²`. -/
theorem more_holes {n k m : ℕ} (h1 : 1 ≤ m) (hn : n + k + m = k ^ 2) (hm : m ^ 2 + m + 1 < k) {L ε : ℝ}
    (ε0 : 0 < ε) (hkε : 2 * (k : ℝ) * ε ≤ 1) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hθ : ∀ i, ∃ z : ℤ, |θ i - z * (Real.pi / 2)| ≤ ε) : k - 4 * (m + 1) * (k - 1) * ε ^ 2 ≤ L := by
  choose z hz using hθ
  exact more_holes_aux h1 hn hm ε0 hkε (turn P fun i => -z i) (untilt hz)

end Theory
