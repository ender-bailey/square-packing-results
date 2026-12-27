/-!
# An opposing pair in every hole pattern

A `k` by `k` grid has one hole in each row and column: column `c` has its hole in row `h c`,
and row `r` has its hole in column `v r`. Somewhere two filled cells that touch at a corner point
away from their holes in opposite directions. This holds for every `k`.

The proof counts holes. `count h i j` is the number of holes in the first `i` columns and first
`j` rows, and `gap` compares it with its average. `gap` is 0 on the boundary and not everywhere 0,
so it has a positive maximum or a negative minimum, and the pair is at that corner of the grid.

Core Lean only: no Mathlib and no `native_decide`.
-/

namespace Theory

/-- Holes in the first `i` columns and first `j` rows. -/
def count (h : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | i + 1, j => count h i j + if h i < j then 1 else 0

/-- `k` times (the number of holes less its average). -/
def gap (h : Nat → Nat) (k i j : Nat) : Int :=
  (k : Int) * (count h i j : Int) - (i : Int) * (j : Int)

/-- `h` and `v` describe the same pattern, with one hole in each row and column. -/
structure Holes (k : Nat) (h v : Nat → Nat) : Prop where
  col : ∀ c, c < k → h c < k ∧ v (h c) = c
  row : ∀ r, r < k → v r < k ∧ h (v r) = r

/-- Cells `(c, r)` and `(c + 1, r + 1)`, or `(c + 1, r)` and `(c, r + 1)`, are filled and lie on
opposite sides of their holes, both along their rows and along their columns. -/
def OpposingPair (k : Nat) (h v : Nat → Nat) : Prop :=
  ∃ c r, c + 1 < k ∧ r + 1 < k ∧
    ((c < v r ∧ r < h c ∧ v (r + 1) < c + 1 ∧ h (c + 1) < r + 1) ∨
     (v r < c + 1 ∧ r < h (c + 1) ∧ c < v (r + 1) ∧ h c < r + 1))

theorem count_zero (h : Nat → Nat) (i : Nat) : count h i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [count, ih]

theorem count_full {k : Nat} {h v : Nat → Nat} (H : Holes k h v) :
    ∀ i, i ≤ k → count h i k = i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have := (H.col i (by omega)).1
    simp [count, ih (by omega), this]

/-- One more row adds its hole, if that lies in the first `i` columns. -/
theorem count_row {k : Nat} {h v : Nat → Nat} (H : Holes k h v) {j : Nat} (hj : j < k) :
    ∀ i, i ≤ k → count h i (j + 1) = count h i j + if v j < i then 1 else 0 := by
  intro i
  induction i with
  | zero => intro _; simp [count]
  | succ i ih =>
    intro hi
    have e := ih (by omega)
    have a := H.col i (by omega)
    have b := H.row j hj
    have key : h i = j ↔ v j = i := by
      constructor
      · intro q; rw [← q]; exact a.2
      · intro q; rw [← q]; exact b.2
    simp only [count, e]
    by_cases q : h i = j
    · have := key.1 q
      split <;> split <;> split <;> split <;> omega
    · have : v j ≠ i := fun z => q (key.2 z)
      split <;> split <;> split <;> split <;> omega

theorem count_all {k : Nat} {h v : Nat → Nat} (H : Holes k h v) :
    ∀ j, j ≤ k → count h k j = j := by
  intro j
  induction j with
  | zero => intro _; exact count_zero h k
  | succ j ih =>
    intro hj
    have := (H.row j (by omega)).1
    rw [count_row H (by omega) k (Nat.le_refl k), ih (by omega)]
    simp [this]

/-- A nonempty property of the numbers up to `n` has a largest example. -/
theorem exists_last (P : Nat → Prop) (n : Nat) (ex : ∃ i, i ≤ n ∧ P i) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, j ≤ n → P j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i, hi, p⟩ := ex
    exact ⟨i, hi, p, fun j hj _ => by omega⟩
  | succ n ih =>
    by_cases q : P (n + 1)
    · exact ⟨n + 1, Nat.le_refl _, q, fun j hj _ => hj⟩
    · obtain ⟨i, hi, p⟩ := ex
      have : i ≠ n + 1 := fun e => q (e ▸ p)
      obtain ⟨m, hm, pm, last⟩ := ih ⟨i, by omega, p⟩
      refine ⟨m, by omega, pm, fun j hj pj => last j ?_ pj⟩
      have : j ≠ n + 1 := fun e => q (e ▸ pj)
      omega

/-- A function on the numbers up to `n` has a maximum. -/
theorem exists_max (f : Nat → Int) (n : Nat) : ∃ i, i ≤ n ∧ ∀ j, j ≤ n → f j ≤ f i := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, fun j hj => by simp [Nat.le_zero.1 hj]⟩
  | succ n ih =>
    obtain ⟨i, hi, m⟩ := ih
    by_cases q : f i ≤ f (n + 1)
    · refine ⟨n + 1, Nat.le_refl _, fun j hj => ?_⟩
      by_cases e : j = n + 1
      · rw [e]; exact Int.le_refl _
      · exact Int.le_trans (m j (by omega)) q
    · refine ⟨i, by omega, fun j hj => ?_⟩
      by_cases e : j = n + 1
      · rw [e]; omega
      · exact m j (by omega)

/-- A function on a square of grid points that is 0 on the boundary and positive somewhere has an
inner point that is a maximum, with strictly smaller values just right of it and just above it. -/
theorem exists_corner (f : Nat → Nat → Int) (k : Nat)
    (left : ∀ j, j ≤ k → f 0 j = 0) (right : ∀ j, j ≤ k → f k j = 0)
    (low : ∀ i, i ≤ k → f i 0 = 0) (high : ∀ i, i ≤ k → f i k = 0)
    (pos : ∃ i j, i ≤ k ∧ j ≤ k ∧ 0 < f i j) :
    ∃ a b, a + 1 < k ∧ b + 1 < k ∧
      f a (b + 1) ≤ f (a + 1) (b + 1) ∧ f (a + 1 + 1) (b + 1) < f (a + 1) (b + 1) ∧
      f (a + 1) b ≤ f (a + 1) (b + 1) ∧ f (a + 1) (b + 1 + 1) < f (a + 1) (b + 1) := by
  -- the maximum of each column of points, then the largest of those
  have cols : ∀ i, ∃ j, j ≤ k ∧ ∀ j', j' ≤ k → f i j' ≤ f i j := fun i => exists_max (f i) k
  obtain ⟨i₀, hi₀, top⟩ := exists_max (fun i => f i (Classical.choose (cols i))) k
  have max₀ : ∀ i j, i ≤ k → j ≤ k → f i j ≤ f i₀ (Classical.choose (cols i₀)) := fun i j hi hj =>
    Int.le_trans ((Classical.choose_spec (cols i)).2 j hj) (top i hi)
  have at₀ : ∃ i, i ≤ k ∧ ∃ j, j ≤ k ∧ f i j = f i₀ (Classical.choose (cols i₀)) :=
    ⟨i₀, hi₀, _, (Classical.choose_spec (cols i₀)).1, rfl⟩
  generalize f i₀ (Classical.choose (cols i₀)) = t at max₀ at₀
  obtain ⟨i, hi, ⟨j₁, hj₁, e₁⟩, lasti⟩ := exists_last _ k at₀
  obtain ⟨j, hj, (e : f i j = t), lastj⟩ := exists_last (fun j => f i j = t) k ⟨j₁, hj₁, e₁⟩
  have tpos : 0 < t := by
    obtain ⟨p, q, hp, hq, h⟩ := pos
    exact Int.lt_of_lt_of_le h (max₀ p q hp hq)
  have i0 : i ≠ 0 := by intro z; rw [z, left j hj] at e; omega
  have ik : i ≠ k := by intro z; rw [z, right j hj] at e; omega
  have j0 : j ≠ 0 := by intro z; rw [z, low i hi] at e; omega
  have jk : j ≠ k := by intro z; rw [z, high i hi] at e; omega
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  have r := max₀ (a + 1 + 1) (b + 1) (by omega) (by omega)
  have u := max₀ (a + 1) (b + 1 + 1) (by omega) (by omega)
  have r' : f (a + 1 + 1) (b + 1) ≠ t := fun z => by
    have := lasti (a + 1 + 1) (by omega) ⟨b + 1, by omega, z⟩
    omega
  have u' : f (a + 1) (b + 1 + 1) ≠ t := fun z => by
    have := lastj (b + 1 + 1) (by omega) z
    omega
  refine ⟨a, b, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact max₀ _ _ (by omega) (by omega)
  · omega
  · rw [e]; exact max₀ _ _ (by omega) (by omega)
  · omega

/-- **Every hole pattern has an opposing pair**, for every `k ≥ 2`. -/
theorem exists_opposingPair {k : Nat} {h v : Nat → Nat} (hk : 2 ≤ k) (H : Holes k h v) :
    OpposingPair k h v := by
  have left : ∀ j, j ≤ k → gap h k 0 j = 0 := fun j _ => by simp [gap, count]
  have right : ∀ j, j ≤ k → gap h k k j = 0 := fun j hj => by simp [gap, count_all H j hj]
  have low : ∀ i, i ≤ k → gap h k i 0 = 0 := fun i _ => by simp [gap, count_zero]
  have high : ∀ i, i ≤ k → gap h k i k = 0 := fun i hi => by
    simp only [gap, count_full H i hi, Int.mul_comm (k : Int)]; omega
  -- differences between neighbouring points
  have dcol : ∀ i j, gap h k (i + 1) j = gap h k i j + (if h i < j then (k : Int) else 0) - j := by
    intro i j
    simp only [gap, count]
    split <;> simp [Int.mul_add, Int.add_mul] <;> omega
  have drow : ∀ i j, i ≤ k → j < k →
      gap h k i (j + 1) = gap h k i j + (if v j < i then (k : Int) else 0) - i := by
    intro i j hi hj
    simp only [gap, count_row H hj i hi]
    split <;> simp [Int.mul_add] <;> omega
  have one : gap h k 1 1 ≠ 0 := by
    have := dcol 0 1
    rw [left 1 (by omega)] at this
    simp only [Nat.zero_add] at this
    split at this <;> omega
  by_cases s : 0 < gap h k 1 1
  · obtain ⟨a, b, ha, hb, p, q, r, t⟩ := exists_corner (gap h k) k left right low high
      ⟨1, 1, by omega, by omega, s⟩
    refine ⟨a, b, ha, hb, Or.inr ?_⟩
    have c₁ := dcol a (b + 1)
    have c₂ := dcol (a + 1) (b + 1)
    have r₁ := drow (a + 1) b (by omega) (by omega)
    have r₂ := drow (a + 1) (b + 1) (by omega) (by omega)
    split at c₁ <;> split at c₂ <;> split at r₁ <;> split at r₂ <;> omega
  · obtain ⟨a, b, ha, hb, p, q, r, t⟩ := exists_corner (fun i j => -gap h k i j) k
      (fun j hj => by simp [left j hj]) (fun j hj => by simp [right j hj])
      (fun i hi => by simp [low i hi]) (fun i hi => by simp [high i hi])
      ⟨1, 1, by omega, by omega, by omega⟩
    refine ⟨a, b, ha, hb, Or.inl ?_⟩
    have c₁ := dcol a (b + 1)
    have c₂ := dcol (a + 1) (b + 1)
    have r₁ := drow (a + 1) b (by omega) (by omega)
    have r₂ := drow (a + 1) (b + 1) (by omega) (by omega)
    split at c₁ <;> split at c₂ <;> split at r₁ <;> split at r₂ <;> omega

end Theory

