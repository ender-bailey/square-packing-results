import Theory.Crossing
import Theory.TiltBound
import Theory.Pattern

/-!
# The fewest holes that loosen a grid

`few_holes`: let `m ≥ 1` and `k > m² + m + 1`. If `k² - k - m` unit squares, each within `ε` of upright up to quarter
turns, fit in side `L`, and `2 k ε ≤ 1`, then `L ≥ k - 2 k² ε²`. So small tilts can't save a length in proportion to
the tilt.

`fewest_holes` puts it together with `beats_grid`: they can as soon as `k + m` cells are empty, where `m` is the least
number with `k ≤ m² + m + 1`, and not before.

Rows are taken a little lower than 1, so no limit
is needed.
-/

namespace Theory

open Sq26 Finset

/-! ## Rows and raised squares -/

/-- `r i` is the row of the number `z i` when rows have height `w`. `R i` says that `z i` is raised above its row, by
`h` or more. -/
structure Sorted {n : ℕ} (k : ℕ) (w h : ℝ) (z : Fin n → ℝ) (r : Fin n → ℕ) (R : Fin n → Prop) : Prop where
  lt : ∀ i, r i < k
  row : ∀ i, r i * w ≤ z i ∧ z i < r i * w + w
  up : ∀ i, R i → r i + 1 < k ∧ r i * w + h ≤ z i
  whole : ∀ i, ¬R i → z i < r i * w + h

theorem exists_cells {n k : ℕ} {w h : ℝ} (h0 : 0 < w) (hk : k - 1 ≤ k * w) (hh : (k - 1) * w + h = k - 1)
    {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i ∧ z i < k - 1) : ∃ r R, Sorted k w h z r R := by
  have row : ∀ i, (⌊z i / w⌋₊ : ℝ) * w ≤ z i ∧ z i < ⌊z i / w⌋₊ * w + w := fun i => by
    have a := Nat.floor_le (div_nonneg (hz i).1 h0.le)
    have b := Nat.lt_floor_add_one (z i / w)
    rw [le_div_iff₀ h0] at a
    rw [div_lt_iff₀ h0] at b
    exact ⟨a, by linarith⟩
  have lt : ∀ i, ⌊z i / w⌋₊ < k := fun i => by
    rw [Nat.floor_lt (div_nonneg (hz i).1 h0.le), div_lt_iff₀ h0]
    linarith [(hz i).2]
  refine ⟨fun i => ⌊z i / w⌋₊, fun i => ⌊z i / w⌋₊ * w + h ≤ z i, lt, row, fun i hi => ⟨?_, hi⟩,
    fun i hi => not_le.1 hi⟩
  by_contra hc
  have e : ⌊z i / w⌋₊ + 1 = k := by have := lt i; omega
  have e' : (⌊z i / w⌋₊ : ℝ) = k - 1 := by rw [← e]; push_cast; ring
  rw [e'] at hi
  linarith [(hz i).2]

namespace Sorted

variable {n k : ℕ} {w h : ℝ} {z : Fin n → ℝ} {r : Fin n → ℕ} {R : Fin n → Prop}

theorem same (S : Sorted k w h z r R) {i j : Fin n} (e : r i = r j) : |z i - z j| < w := by
  have a := S.row i
  have b := S.row j
  rw [e] at a
  rw [abs_lt]
  constructor <;> linarith

/-- Both numbers are just above the line between the rows `q` and `q + 1`. -/
theorem line (S : Sorted k w h z r R) {i j : Fin n} {q : ℕ} (hi : r i = q ∧ R i ∨ r i = q + 1 ∧ ¬R i)
    (hj : r j = q ∧ R j ∨ r j = q + 1 ∧ ¬R j) : |z i - z j| < w := by
  have key : ∀ i j, r i = q ∧ R i → r j = q + 1 ∧ ¬R j → |z i - z j| < w := by
    rintro i j ⟨a, b⟩ ⟨a', b'⟩
    have c1 := S.row i
    have c2 := S.row j
    have c3 := (S.up i b).2
    have c4 := S.whole j b'
    rw [a] at c1 c3
    rw [a'] at c2 c4
    push_cast at c2 c4
    rw [abs_lt]
    constructor <;> linarith
  rcases hi with a | a <;> rcases hj with b | b
  · exact S.same (a.1.trans b.1.symm)
  · exact key i j a b
  · rw [abs_sub_comm]; exact key j i b a
  · exact S.same (a.1.trans b.1.symm)

theorem next (S : Sorted k w h z r R) (h1 : w ≤ 1) {i j : Fin n} (e : r j = r i + 1) :
    z i < z j ∧ |z i - z j| ≤ 2 := by
  have a := S.row i
  have b := S.row j
  rw [e] at b
  push_cast at b
  refine ⟨by linarith, ?_⟩
  rw [abs_le]
  constructor <;> linarith

theorem on_line (S : Sorted k w h z r R) (h0 : 0 ≤ h) {i : Fin n} {q : ℕ} (hi : r i = q ∨ r i = q + 1 ∧ ¬R i) :
    |z i - (q * w + (w + h) / 2)| ≤ (w + h) / 2 := by
  have c := S.row i
  rw [abs_le]
  rcases hi with a | ⟨a, b⟩
  · rw [a] at c
    constructor <;> linarith
  · have := S.whole i b
    rw [a] at this c
    push_cast at this c
    constructor <;> linarith

end Sorted

/-! ## From squares to cells -/

theorem Side.symm {ε α β : ℝ} {p q : ℝ × ℝ} (h : Side ε p q α β) : Side ε q p β α := by
  obtain ⟨c, s, S, hs, h⟩ := h
  refine ⟨c, s, S, hs.symm, ?_⟩
  rw [abs_sub_comm (Real.sin α), ← abs_neg ((p.1 - q.1) * c + _)]
  exact h.trans_eq (congrArg _ (by ring))

/-- The cells without a square. -/
def empties {n : ℕ} (k : ℕ) (cell : Fin n → ℕ × ℕ) : Finset (ℕ × ℕ) := (range k ×ˢ range k) \ univ.image cell

theorem not_mem_empties {n k : ℕ} {cell : Fin n → ℕ × ℕ} {x : ℕ × ℕ} (h1 : x.1 < k) (h2 : x.2 < k) :
    x ∉ empties k cell ↔ ∃ i, cell i = x := by
  simp [empties, h1, h2]

section Cells

variable {n k : ℕ} {L ε h : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} {C D : Fin n → ℕ} {S R : Fin n → Prop}

/-- The steps along a chain. -/
theorem chain_steps {m : ℕ} (hε' : ε ≤ 1 / 8) {σ : ℕ → Fin n}
    (hy : ∀ q < m, |(p (σ q)).2 - (p (σ (q + 1))).2| ≤ 2) (hx : ∀ q < m, (p (σ q)).1 < (p (σ (q + 1))).1)
    (hW : ∀ q < m, Side ε (p (σ q)) (p (σ (q + 1))) (θ (σ q)) (θ (σ (q + 1)))) :
    ∃ r : ℕ → ℝ, ∀ q < m, (r q = Real.sin (θ (σ q)) ∨ r q = Real.sin (θ (σ (q + 1)))) ∧ |r q| ≤ ε ∧
      (p (σ q)).1 + 1 + (1 / 2 - 3 / 4 * ε) * |Real.sin (θ (σ (q + 1))) - Real.sin (θ (σ q))| -
        ((p (σ (q + 1))).2 - (p (σ q)).2) * r q ≤ (p (σ (q + 1))).1 := by
  have steps : ∀ q, ∃ s, q < m → (s = Real.sin (θ (σ q)) ∨ s = Real.sin (θ (σ (q + 1)))) ∧ |s| ≤ ε ∧
      (p (σ q)).1 + 1 + (1 / 2 - 3 / 4 * ε) * |Real.sin (θ (σ (q + 1))) - Real.sin (θ (σ q))| -
        ((p (σ (q + 1))).2 - (p (σ q)).2) * s ≤ (p (σ (q + 1))).1 := fun q => by
    by_cases hq : q < m
    · obtain ⟨s, h⟩ := (hW q hq).step hε' (hx q hq) (hy q hq)
      exact ⟨s, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose r hr using steps
  exact ⟨r, hr⟩

/-- **Lemma 1.** The squares `σ 0, …, σ m` reach from wall to wall, each separated sideways from the next one on its
right, and all heights lie within `1 + 2 η`. -/
theorem no_chain {m : ℕ} (hm : 1 ≤ m) (ε0 : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (P : IsPacking n L p θ) (hθ : ∀ i, |θ i| ≤ ε)
    {σ : ℕ → Fin n} {η y₀ : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) (hy : ∀ q ≤ m, |(p (σ q)).2 - y₀| ≤ 1 / 2 + η)
    (hx : ∀ q < m, (p (σ q)).1 < (p (σ (q + 1))).1)
    (hW : ∀ q < m, Side ε (p (σ q)) (p (σ (q + 1))) (θ (σ q)) (θ (σ (q + 1)))) :
    m + 1 - 2 * (m + 1) * (η + 3 / 4 * ε) * ε ≤ L := by
  obtain ⟨r, hr⟩ := chain_steps hε' (fun q hq => by
    have a := abs_le.1 (hy q hq.le)
    have b := abs_le.1 (hy (q + 1) hq)
    rw [abs_le]
    constructor <;> linarith) hx hW
  have sm : ∀ i, |Real.sin (θ i)| ≤ ε := fun i => (small (hθ i)).sin
  obtain ⟨d, hd⟩ : ∃ d, d = (η + 3 / 4 * ε) * ε := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  have more : ∀ u, 0 ≤ u → u ≤ ε → (1 / 2 + η) * u ≤ (1 / 2 - 3 / 4 * ε) * u + d := fun u u0 u1 => by
    have := mul_le_mul_of_nonneg_left u1 (by linarith : 0 ≤ η + 3 / 4 * ε)
    rw [hd]
    nlinarith
  have w0 := wall_width hε' (hθ (σ 0))
  have wm := wall_width hε' (hθ (σ m))
  have m0 := more _ (abs_nonneg _) (sm (σ 0))
  have mm := more _ (abs_nonneg _) (sm (σ m))
  have := tilted_chain (X := 1) (lam := 1 / 2 + η) (L := L + d * (2 * m + 2)) (loss := 0) (c := y₀) (c' := y₀)
    le_rfl hm (x := fun q => (p (σ q)).1 + d * (2 * q + 1)) (y := fun q => (p (σ q)).2)
    (t := fun q => Real.sin (θ (σ q))) (r := fun q => if q = 0 then 0 else r (q - 1))
    (by have := (wall (P.inside (σ 0))).1; push_cast; linarith)
    (by have := (wall (P.inside (σ m))).2.1; linarith)
    (fun q hq => by
      have h := (hr q hq).2.2
      have h2 : (1 / 2 + η) * |Real.sin (θ (σ (q + 1))) - Real.sin (θ (σ q))| ≤
          (1 / 2 - 3 / 4 * ε) * |Real.sin (θ (σ (q + 1))) - Real.sin (θ (σ q))| + 2 * d := by
        have a := (abs_sub (Real.sin (θ (σ (q + 1)))) (Real.sin (θ (σ q)))).trans
          (add_le_add (sm (σ (q + 1))) (sm (σ q)))
        have b := more (|Real.sin (θ (σ (q + 1))) - Real.sin (θ (σ q))| / 2) (by positivity) (by linarith)
        linarith
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      push_cast
      linarith)
    (fun q hq => by simpa using (hr q hq).1) (by simp) (fun q hq => hy q (by omega)) (fun q _ hq => hy q hq)
    (by simp)
  rw [hd] at this
  linarith

/-- Two squares in one cell are the same. -/
theorem cell_inj (ε0 : 0 < ε) (hε' : ε ≤ 1 / 8) (P : IsPacking n L p θ) (hθ : ∀ i, |θ i| ≤ ε)
    (SX : Sorted k (1 - 2 * ε) h (fun i => (p i).1 - 1 / 2) C S)
    (SY : Sorted k (1 - 2 * ε) h (fun i => (p i).2 - 1 / 2) D R) {i j : Fin n} (h1 : C i = C j) (h2 : D i = D j) :
    i = j := by
  by_contra hij
  have a := SX.same h1
  have b := SY.same h2
  simp only [sub_sub_sub_cancel_right] at a b
  rcases side_or hε' (hθ i) (hθ j) (P.disjoint i j hij) with s | s
  · exact s.far hε' a (by linarith)
  · exact s.far hε' b (by dsimp only; linarith)

/-- The rows of a packing. -/
structure Rows (k : ℕ) (L ε h : ℝ) (p : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (C D : Fin n → ℕ) (S R : Fin n → Prop) : Prop
    where
  packing : IsPacking n L p θ
  tilt : ∀ i, |θ i| ≤ ε
  columns : Sorted k (1 - 2 * ε) h (fun i => (p i).1 - 1 / 2) C S
  rows : Sorted k (1 - 2 * ε) h (fun i => (p i).2 - 1 / 2) D R

/-- The holes, the raised cells and the pairs that are separated sideways. -/
abbrev Facts (k : ℕ) (ε : ℝ) (p : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (C D : Fin n → ℕ) (R : Fin n → Prop)
    (F : (k : ℕ) → (H : Finset (ℕ × ℕ)) → (R : ℕ × ℕ → Prop) → (W : ℕ × ℕ → ℕ × ℕ → Prop) → Prop) : Prop :=
  F k (empties k fun i => (C i, D i)) (fun x => ∃ i, (C i, D i) = x ∧ R i)
    fun x y => ∀ i j, (C i, D i) = x → (C j, D j) = y → Side ε (p i) (p j) (θ i) (θ j)

theorem row_facts (ε0 : 0 < ε) (hε' : ε ≤ 1 / 8) (A : Rows k L ε h p θ C D S R) :
    Facts k ε p θ C D R RowFacts := by
  obtain ⟨P, hθ, SX, SY⟩ := A
  have w1 : 1 - 2 * ε ≤ 1 := by linarith
  have inj : ∀ i j, (C i, D i) = (C j, D j) → i = j := fun i j h => by
    rw [Prod.mk.injEq] at h
    exact cell_inj ε0 hε' P hθ SX SY h.1 h.2
  -- squares in neighbouring columns at nearly the same height are separated sideways
  have side : ∀ i j, C j = C i + 1 → |(p i).2 - (p j).2| < 1 - 2 * ε → Side ε (p i) (p j) (θ i) (θ j) := by
    intro i j h1 h2
    have a := (SX.next w1 h1).2
    simp only [sub_sub_sub_cancel_right] at a
    refine (side_or hε' (hθ i) (hθ j) (P.disjoint i j fun h => ?_)).resolve_right fun s => s.far hε' h2 a
    rw [h] at h1; omega
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · simp only [empties, mem_sdiff, mem_product, mem_range] at hx
    exact hx.1
  · rintro c r ⟨i, hi, hR⟩
    rw [Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    have u := (SY.up i hR).1
    refine ⟨(not_mem_empties (SX.lt i) (SY.lt i)).2 ⟨i, rfl⟩, SX.lt i, u, ?_⟩
    by_contra h
    rw [not_or, not_mem_empties (SX.lt i) u] at h
    obtain ⟨⟨j, hj⟩, h⟩ := h
    have hR' : ¬R j := fun h' => h ⟨j, hj, h'⟩
    rw [Prod.mk.injEq] at hj
    have a := SX.same  hj.1.symm
    have b := SY.line  (.inl ⟨rfl, hR⟩) (.inr ⟨hj.2, hR'⟩)
    simp only [sub_sub_sub_cancel_right] at a b
    have ne : i ≠ j := fun e => by rw [← e] at hj; omega
    rcases side_or hε' (hθ i) (hθ j) (P.disjoint i j ne) with s | s
    · exact s.far hε' a (by linarith)
    · exact s.far hε' b (by dsimp only; linarith)
  · intro c r _ _ _ _ i j hi hj
    rw [Prod.mk.injEq] at hi hj
    have b := SY.same  (hi.2.trans hj.2.symm)
    simp only [sub_sub_sub_cancel_right] at b
    exact side i j (by omega) b
  · rintro r x y _ hxy _ ⟨-, hx⟩ ⟨-, hy⟩ i j rfl rfl
    have key : ∀ i, (D i = r ∧ (∃ j, (C j, D j) = (C i, D i) ∧ R j) ∨
        D i = r + 1 ∧ ¬∃ j, (C j, D j) = (C i, D i) ∧ R j) → D i = r ∧ R i ∨ D i = r + 1 ∧ ¬R i := by
      rintro i (⟨h1, j, h2, h3⟩ | ⟨h1, h2⟩)
      · exact .inl ⟨h1, inj j i h2 ▸ h3⟩
      · exact .inr ⟨h1, fun h => h2 ⟨i, rfl, h⟩⟩
    have b := SY.line  (key i hx) (key j hy)
    simp only [sub_sub_sub_cancel_right] at b
    exact side i j hxy b

/-- The squares of a chain of cells. -/
theorem chain_squares (hk : 1 ≤ k) {f : ℕ → ℕ × ℕ}
    (hf : ∀ c < k, (f c).1 = c ∧ f c ∉ (empties k fun i => (C i, D i)) ∧ (f c).2 < k) :
    ∃ σ : ℕ → Fin n, ∀ c < k, (C (σ c), D (σ c)) = f c ∧ C (σ c) = c := by
  have ex : ∀ c, ∃ i, c < k → (C i, D i) = f c := fun c => by
    by_cases hc : c < k
    · obtain ⟨h1, h2, h3⟩ := hf c hc
      obtain ⟨i, hi⟩ := (not_mem_empties (by omega) h3).1 h2
      exact ⟨i, fun _ => hi⟩
    · obtain ⟨h1, h2, h3⟩ := hf 0 (by omega)
      obtain ⟨i, hi⟩ := (not_mem_empties (by omega) h3).1 h2
      exact ⟨i, fun h => absurd h hc⟩
  choose σ hσ using ex
  refine ⟨σ, fun c hc => ⟨hσ c hc, ?_⟩⟩
  have h := (hf c hc).1
  rwa [← hσ c hc] at h

/-- Along such a chain the side can't be much below `k`. -/
theorem chain_side (hk : 2 ≤ k) (ε0 : 0 < ε) (hε' : ε ≤ 1 / 8) (A : Rows k L ε h p θ C D S R)
    (h2 : 0 ≤ h / 2 - ε) (h1 : h ≤ 1) {r : ℕ} {f : ℕ → ℕ × ℕ}
    (hf : Facts k ε p θ C D R fun k H R W => LineChain k H R W r f) : k - k * (h - ε / 2) * ε ≤ L := by
  obtain ⟨hr, hf, hW⟩ := hf
  obtain ⟨σ, hσ⟩ := chain_squares (by omega) fun c hc =>
    ⟨(hf c hc).1, (hf c hc).2.1, by have := (hf c hc).2.2; omega⟩
  obtain ⟨P, hθ, SX, SY⟩ := A
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have := no_chain (m := m) (σ := σ) (η := h / 2 - ε) (y₀ := r * (1 - 2 * ε) + (1 - 2 * ε + h) / 2 + 1 / 2)
    (by omega) ε0.le hε' P hθ h2 (by linarith) (fun q hq => ?_)
    (fun q hq => ?_) fun q hq => hW q (by omega) _ _ (hσ q (by omega)).1 (hσ (q + 1) (by omega)).1
  · push_cast
    linarith
  · obtain ⟨h1, -, h3⟩ := hf q (by omega)
    rw [← (hσ q (by omega)).1] at h3
    have := SY.on_line (i := σ q) (q := r) (by linarith) (h3.imp id fun h => ⟨h.1, fun h' => h.2 ⟨_, rfl, h'⟩⟩)
    rw [sub_sub, add_comm (1 / 2 : ℝ)] at this
    exact this.trans_eq (by ring)
  · have := (SX.next (i := σ q) (j := σ (q + 1)) (by linarith)
      (by rw [(hσ q (by omega)).2, (hσ (q + 1) (by omega)).2])).1
    linarith

end Cells

/-! ## The theorem -/

/-- With too few holes, the rows of the packing or of the one with the axes exchanged have a chain. -/
theorem exists_chain {n k m : ℕ} (h1 : 1 ≤ m) (hn : n + k + m = k ^ 2) (hm : m ^ 2 + m + 1 < k) {L ε : ℝ}
    (ε0 : 0 < ε) (hkε : 2 * (k : ℝ) * ε ≤ 1) (hL : L < k) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hθ : ∀ i, |θ i| ≤ ε) : ∃ (p : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) (C D : Fin n → ℕ) (S R : Fin n → Prop) (r : ℕ)
      (f : ℕ → ℕ × ℕ), Rows k L ε (2 * (k - 1) * ε) p θ C D S R ∧ (empties k fun i => (C i, D i)).card = k + m ∧
      Facts k ε p θ C D R fun k H R W => LineChain k H R W r f := by
  classical
  have hk : 4 ≤ k := by nlinarith
  have k4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hε' : ε ≤ 1 / 8 := by nlinarith
  obtain ⟨h, hh⟩ : ∃ h, h = 2 * (k - 1) * ε := ⟨_, rfl⟩
  have w0 : 0 < 1 - 2 * ε := by linarith
  have w1 : (k : ℝ) - 1 ≤ k * (1 - 2 * ε) := by linarith
  have w2 : ((k : ℝ) - 1) * (1 - 2 * ε) + h = k - 1 := by rw [hh]; ring
  have hc := fun i => centre_in (P.inside i)
  obtain ⟨C, S, SX⟩ := exists_cells (k := k) (z := fun i => (p i).1 - 1 / 2) w0 w1 w2
    fun i => ⟨by linarith [(hc i).1.1], by linarith [(hc i).1.2]⟩
  obtain ⟨D, R, SY⟩ := exists_cells (k := k) (z := fun i => (p i).2 - 1 / 2) w0 w1 w2
    fun i => ⟨by linarith [(hc i).2.1], by linarith [(hc i).2.2]⟩
  have inj : Function.Injective fun i => (C i, D i) := fun i j h => by
    simp only [Prod.mk.injEq] at h
    exact cell_inj ε0 hε' P hθ SX SY h.1 h.2
  have A : Rows k L ε h p θ C D S R := ⟨P, hθ, SX, SY⟩
  have A' : Rows k L ε h (fun i => ((p i).2, (p i).1)) (fun i => -θ i) D C R S :=
    ⟨swap P, fun i => by rw [abs_neg]; exact hθ i, SY, SX⟩
  have G := row_facts ε0 hε' A
  have G' := row_facts ε0 hε' A'
  have e : (empties k fun i => (D i, C i)) = (empties k fun i => (C i, D i)).image swapCell := by
    ext ⟨a, b⟩
    rw [mem_swapCell]
    simp only [empties, mem_sdiff, mem_product, mem_range, mem_image, mem_univ, true_and, Prod.mk.injEq,
      and_comm]
  have count : ∀ C D : Fin n → ℕ, (∀ i, C i < k) → (∀ i, D i < k) → (Function.Injective fun i => (C i, D i)) →
      (empties k fun i => (C i, D i)).card = k + m := fun C D hC hD inj => by
    have h : univ.image (fun i => (C i, D i)) ⊆ range k ×ˢ range k := fun x hx => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact mem_product.2 ⟨mem_range.2 (hC i), mem_range.2 (hD i)⟩
    rw [empties, card_sdiff_of_subset h, card_image_of_injective _ inj, card_univ, Fintype.card_fin, card_product,
      card_range, ← sq]
    omega
  have card := count C D SX.lt SY.lt inj
  have card' := count D C SY.lt SX.lt fun i j h => inj (by simp only [Prod.mk.injEq] at h ⊢; exact h.symm)
  unfold Facts at G'
  rw [e] at G'
  rcases exists_line_chain (by omega) G G' (fun x y hx hy hxy => by
    by_cases h : ∀ i j, (C i, D i) = x → (C j, D j) = y → Side ε (p i) (p j) (θ i) (θ j)
    · exact .inl h
    push Not at h
    obtain ⟨i, j, rfl, rfl, h⟩ := h
    have s := (side_or hε' (hθ i) (hθ j) (P.disjoint i j fun h => hxy (by rw [h]))).resolve_left h
    have same : ∀ a b, (D a, C a) = swapCell (C b, D b) → a = b := fun a b h => by
      simp only [swapCell, Prod.mk.injEq] at h
      exact inj (Prod.ext h.2 h.1)
    refine .inr ⟨fun a b ha hb => ?_, fun a b ha hb => ?_⟩
    · rw [same a i ha, same b j hb]; exact s
    · rw [same a j ha, same b i hb]; exact s.symm) (fun t ht => by
    rw [card] at ht ⊢
    obtain rfl : t = m + 1 := by omega
    nlinarith) with ⟨r, f, F⟩ | ⟨r, f, F⟩
  · exact ⟨p, θ, C, D, S, R, r, f, hh ▸ A, card, F⟩
  · rw [← e] at F
    exact ⟨_, _, D, C, R, S, r, f, hh ▸ A', card', F⟩

theorem few_holes_aux {n k m : ℕ} (h1 : 1 ≤ m) (hn : n + k + m = k ^ 2) (hm : m ^ 2 + m + 1 < k) {L ε : ℝ}
    (ε0 : 0 < ε) (hkε : 2 * (k : ℝ) * ε ≤ 1) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hθ : ∀ i, |θ i| ≤ ε) : k - 2 * (k : ℝ) ^ 2 * ε ^ 2 ≤ L := by
  rcases le_or_gt (k : ℝ) L with hL | hL
  · have : 0 ≤ 2 * (k : ℝ) ^ 2 * ε ^ 2 := by positivity
    linarith
  have hk : 4 ≤ k := by nlinarith
  have k4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨p, θ, C, D, S, R, r, f, A, -, F⟩ := exists_chain h1 hn hm ε0 hkε hL P hθ
  have := chain_side (by omega) ε0 (by nlinarith) A (by nlinarith) (by nlinarith) F
  have : 0 ≤ (k : ℝ) * ε ^ 2 := by positivity
  nlinarith

/-- **Too few holes.** If `k² - k - m` unit squares, each within `ε` of upright up to quarter turns, fit in side `L`,
where `m ≥ 1`, `k > m² + m + 1` and `2 k ε ≤ 1`, then `L ≥ k - 2 k² ε²`. -/
theorem few_holes {n k m : ℕ} (h1 : 1 ≤ m) (hn : n + k + m = k ^ 2) (hm : m ^ 2 + m + 1 < k) {L ε : ℝ}
    (ε0 : 0 < ε) (hkε : 2 * (k : ℝ) * ε ≤ 1) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hθ : ∀ i, ∃ z : ℤ, |θ i - z * (Real.pi / 2)| ≤ ε) : k - 2 * (k : ℝ) ^ 2 * ε ^ 2 ≤ L := by
  choose z hz using hθ
  exact few_holes_aux h1 hn hm ε0 hkε (turn P fun i => -z i) (untilt hz)

/-- **The fewest holes.** Let `m` be the least number with `k ≤ m² + m + 1`. With `k + m` empty cells the squares can
all be turned by any small `θ` and then fit in side `k - θ + (k + 3) θ²`. With fewer empty cells, tilts up to `ε` leave
the side at `k - 3 k² ε²` or more. -/
theorem fewest_holes {k m : ℕ} (hk : 2 ≤ k) (h1 : k ≤ m ^ 2 + m + 1) (h2 : ∀ l < m, l ^ 2 + l + 1 < k) :
    (∀ θ : ℝ, 0 < θ → 4 * ((k : ℝ) + 1) * θ ≤ 1 →
      ∃ p, IsPacking (k ^ 2 - (k + m)) (k - θ + (k + 3) * θ ^ 2) p fun _ => θ) ∧
    ∀ n, k ^ 2 - (k + m) < n → ∀ ε : ℝ, 0 < ε → 9 * (k : ℝ) * ε ≤ 1 →
      ∀ (L : ℝ) (p : Fin n → ℝ × ℝ) (θ : Fin n → ℝ), IsPacking n L p θ →
      (∀ i, ∃ z : ℤ, |θ i - z * (Real.pi / 2)| ≤ ε) → k - 3 * (k : ℝ) ^ 2 * ε ^ 2 ≤ L := by
  refine ⟨fun θ h3 h4 => ?_, fun n hn ε h3 h4 L p θ P hθ => ?_⟩
  · obtain ⟨H, G, hH⟩ := (least_holes hk h1 h2).1
    exact hH ▸ loosened_at (by omega) G h3 h4
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · omega
      · omega⟩
    have hl := h2 l (by omega)
    have hlk : l + 1 ≤ k := by nlinarith
    have hkk : k + (l + 1) ≤ k ^ 2 := by nlinarith
    have hn' : k ^ 2 - (k + (l + 1)) + 1 ≤ n := hn
    have P' : IsPacking (k ^ 2 - (k + (l + 1)) + 1) L (fun i => p (Fin.castLE hn' i)) fun i => θ (Fin.castLE hn' i) :=
      ⟨fun i => P.inside _, fun i j hij => P.disjoint _ _ fun h => hij (Fin.castLE_injective hn' h)⟩
    have hε : 0 ≤ (k : ℝ) ^ 2 * ε ^ 2 := by positivity
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · have e : k * (k - 1) = k ^ 2 - (k + (0 + 1)) + 1 := by rw [Nat.mul_sub_one, ← sq]; omega
      exact side_ge hk h3.le h4 (p := fun i => p (Fin.castLE hn' (Fin.cast e i)))
        (θ := fun i => θ (Fin.castLE hn' (Fin.cast e i)))
        ⟨fun i => P'.inside _, fun i j hij => P'.disjoint _ _ fun h => hij (Fin.cast_injective e h)⟩ fun i => hθ _
    · have := few_holes hl0 (by omega) hl h3 (by nlinarith) P' fun i => hθ _
      linarith

end Theory
