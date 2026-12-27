import Theory.Levels
import Theory.Quarter
import Theory.Mirror
import Theory.Budget
import Theory.Stuck

/-!
# How much small tilts can gain at most

`tilt_bound`: if `k² - k - 1` unit squares, each within `ε` of upright up to quarter turns, fit in side `L`, and
`9 k ε ≤ 1`, then `L ≥ k - (9 k + 5) / 4 · ε²`. It assumes `Cornered k`, a statement about upright squares in side
`k` only: every arrangement has a blocking corner. For `k ≥ 10` we have a proof outside Lean, by hand and
with a solver, which is not published. For `k = 4` to 9 the assumption is false.
-/

namespace Theory

open Sq26 Finset

/-! ## The chain -/

/-- One square of the chain: what its changes of tilt cost pays for its height. `a` separates it from the square
before, `b` from the one after, whose tilt is `t'`. -/
theorem link {lam y c a b t t' : ℝ} (hy : |y - c| ≤ lam) (hb : b = t ∨ b = t') :
    lam * |t' - b| + (y - c) * a ≤ lam * |t - a| + lam * |t' - t| + (y - c) * b := by
  have l0 := (abs_nonneg _).trans hy
  have h1 := mul_le_mul_of_nonneg_right hy (abs_nonneg (a - b))
  rw [← abs_mul] at h1
  have h2 := le_abs_self ((y - c) * (a - b))
  rcases hb with rfl | rfl
  · rw [abs_sub_comm a] at h1
    linarith
  · have h3 := mul_le_mul_of_nonneg_left (abs_sub_le b t a) l0
    rw [abs_sub_comm a] at h1
    rw [sub_self, abs_zero]
    linarith

/-- **The chain.** Squares `0, …, m` stand in a row from wall to wall, `x` and `y` are their centres and `t` the sines
of their tilts. The one that separates `q` from `q + 1` has sine `r (q + 1)`. The heights before square `X` are within
`lam` of `c`, the others within `lam` of `c'`. Only the change from `c` to `c'` can save anything. -/
theorem tilted_chain {m X : ℕ} (X1 : 1 ≤ X) (hX : X ≤ m) {L lam loss c c' : ℝ} {x y t r : ℕ → ℝ}
    (left : 1 / 2 + lam * |t 0| ≤ x 0) (right : x m ≤ L - (1 / 2 + lam * |t m|))
    (step : ∀ q < m, x q + 1 + lam * |t (q + 1) - t q| - (y (q + 1) - y q) * r (q + 1) ≤ x (q + 1))
    (hr : ∀ q < m, r (q + 1) = t q ∨ r (q + 1) = t (q + 1)) (r0 : r 0 = 0)
    (low : ∀ q < X, |y q - c| ≤ lam) (high : ∀ q, X ≤ q → q ≤ m → |y q - c'| ≤ lam)
    (cross : (c' - c) * r X ≤ loss) : m + 1 - loss ≤ L := by
  have main : ∀ q ≤ m, (q < X → q + 1 / 2 + lam * |t q - r q| - (y q - c) * r q ≤ x q) ∧
      (X ≤ q → q + 1 / 2 + lam * |t q - r q| - (y q - c') * r q - loss ≤ x q) := by
    intro q
    induction q with
    | zero =>
      intro _
      refine ⟨fun _ => ?_, fun h => by omega⟩
      rw [r0, sub_zero]; push_cast; linarith
    | succ q ih =>
      intro hq
      obtain ⟨i1, i2⟩ := ih (by omega)
      have s := step q (by omega)
      have h := hr q (by omega)
      push_cast
      refine ⟨fun hqX => ?_, fun hqX => ?_⟩
      · have := i1 (by omega)
        have := link (a := r q) (low q (by omega)) h
        linarith
      · rcases hqX.eq_or_lt with e | e
        · have := i1 (by omega)
          have := link (a := r q) (low q (by omega)) h
          rw [e] at cross
          linarith
        · have := i2 (by omega)
          have := link (a := r q) (high q (by omega) (by omega)) h
          linarith
  have h1 := (main m le_rfl).2 hX
  have h2 := link (a := r m) (t := t m) (t' := 0) (b := 0) (high m hX le_rfl) (.inr rfl)
  simp only [sub_zero, zero_sub, abs_neg, abs_zero, mul_zero] at h2
  linarith

/-! ## Two squares and the walls -/

theorem pair_width {ε α β : ℝ} (hε' : ε ≤ 1 / 8) (hα : |α| ≤ ε) (hβ : |β| ≤ ε) :
    1 + (1 - 3 / 2 * ε) * |Real.sin α - Real.sin β| ≤ |Real.cos β * Real.cos α + Real.sin β * Real.sin α| +
      |-Real.sin β * Real.cos α + Real.cos β * Real.sin α| := by
  have ε0 := (abs_nonneg α).trans hα
  have e1 : Real.cos β * Real.cos α + Real.sin β * Real.sin α = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((α - β) / 2)
    have h' := Real.cos_sq_add_sin_sq ((α - β) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_sub] at h
    linarith
  have e2 : -Real.sin β * Real.cos α + Real.cos β * Real.sin α =
      2 * Real.sin ((α - β) / 2) * Real.cos ((α - β) / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero, Real.sin_sub]; ring
  have e3 := Real.sin_sub_sin α β
  have hx : |(α - β) / 2| ≤ ε := by
    rw [abs_div, abs_two]
    linarith [abs_sub α β]
  have S := small hx
  rw [e1, e2, e3, abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
  have c1 := Real.abs_cos_le_one ((α + β) / 2)
  have c2 := S.ge
  have s1 := S.sin
  have s2 := sq_abs (Real.sin ((α - β) / 2))
  rw [← s2]
  set u := |Real.sin ((α - β) / 2)|
  have u0 : 0 ≤ u := abs_nonneg _
  have h1 := le_abs_self (1 - 2 * u ^ 2)
  have h2 := le_abs_self (Real.cos ((α - β) / 2))
  have h3 : (1 - 3 / 2 * ε) * (2 * u * |Real.cos ((α + β) / 2)|) ≤ (1 - 3 / 2 * ε) * (2 * u) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) c1) (by linarith)
  have h4 : 2 * u * (1 - ε ^ 2 / 2) ≤ 2 * u * |Real.cos ((α - β) / 2)| :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : 0 ≤ u * (ε - u) := mul_nonneg u0 (by linarith)
  have h6 : 0 ≤ u * (ε * (1 / 8 - ε)) := by apply mul_nonneg u0; exact mul_nonneg ε0 (by linarith)
  have h7 : 0 ≤ u * ε := mul_nonneg u0 ε0
  linarith

/-- The squares at `p` and `q` are separated sideways, along an edge direction of one of them. -/
def Side (ε : ℝ) (p q : ℝ × ℝ) (α β : ℝ) : Prop :=
  ∃ c s : ℝ, Small ε c s ∧ (s = Real.sin α ∨ s = Real.sin β) ∧
    1 + (1 / 2 - 3 / 4 * ε) * |Real.sin β - Real.sin α| ≤ |(q.1 - p.1) * c + (q.2 - p.2) * s|

theorem side_or {ε α β : ℝ} {p q : ℝ × ℝ} (hε' : ε ≤ 1 / 8) (hα : |α| ≤ ε) (hβ : |β| ≤ ε)
    (h : Disjoint (openSquare p α) (openSquare q β)) :
    Side ε p q α β ∨ Side ε (p.2, p.1) (q.2, q.1) (-α) (-β) := by
  have w1 := pair_width hε' hα hβ
  have w2 := pair_width hε' hβ hα
  rw [abs_sub_comm] at w1
  obtain ⟨c, s, hcs, H⟩ := parted (E := 1 + (1 / 2 - 3 / 4 * ε) * |Real.sin β - Real.sin α|)
    (by linarith) (by linarith) h
  have A : Small ε c s ∧ (s = Real.sin α ∨ s = Real.sin β) := by
    rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨small hα, .inl rfl⟩
    · exact ⟨small hβ, .inr rfl⟩
  have B : Small ε c (-s) := ⟨by rw [neg_sq]; exact A.1.sq, A.1.le, A.1.ge, by rw [abs_neg]; exact A.1.sin⟩
  have B' : -s = Real.sin (-α) ∨ -s = Real.sin (-β) := by
    rw [Real.sin_neg, Real.sin_neg]; exact A.2.imp (congrArg _) (congrArg _)
  have e : |Real.sin (-β) - Real.sin (-α)| = |Real.sin β - Real.sin α| := by
    rw [Real.sin_neg, Real.sin_neg, ← abs_neg]; congr 1; ring
  rcases H with H | H | H | H
  · exact .inl ⟨c, s, A.1, A.2, H.trans (le_abs_self _)⟩
  · refine .inr ⟨c, -s, B, B', ?_⟩
    rw [e]; exact H.trans (le_of_eq_of_le (by ring) (le_abs_self _))
  · exact .inl ⟨c, s, A.1, A.2, H.trans (le_of_eq_of_le (by ring) (neg_le_abs _))⟩
  · refine .inr ⟨c, -s, B, B', ?_⟩
    rw [e]; exact H.trans (le_of_eq_of_le (by ring) (neg_le_abs _))

/-- Squares close to each other across are not separated sideways. -/
theorem Side.far {ε α β : ℝ} {p q : ℝ × ℝ} (hε' : ε ≤ 1 / 8) (h : Side ε p q α β)
    (hx : |p.1 - q.1| < 1 - 2 * ε) (hy : |p.2 - q.2| ≤ 2) : False := by
  obtain ⟨c, s, S, -, h⟩ := h
  have c0 : 0 ≤ c := by nlinarith [S.ge, (abs_nonneg s).trans S.sin]
  have h1 := abs_add_le ((q.1 - p.1) * c) ((q.2 - p.2) * s)
  rw [abs_mul, abs_mul, abs_sub_comm q.1, abs_sub_comm q.2, abs_of_nonneg c0] at h1
  have h2 := mul_le_mul_of_nonneg_left S.le (abs_nonneg (p.1 - q.1))
  have h3 := mul_le_mul hy S.sin (abs_nonneg _) (by norm_num)
  have h4 : 0 ≤ (1 / 2 - 3 / 4 * ε) * |Real.sin β - Real.sin α| := mul_nonneg (by linarith) (abs_nonneg _)
  linarith

/-- The step from one square to the next one on its right. -/
theorem Side.step {ε α β : ℝ} {p q : ℝ × ℝ} (hε' : ε ≤ 1 / 8) (h : Side ε p q α β) (hx : p.1 < q.1)
    (hy : |p.2 - q.2| ≤ 2) : ∃ s, (s = Real.sin α ∨ s = Real.sin β) ∧ |s| ≤ ε ∧
      p.1 + 1 + (1 / 2 - 3 / 4 * ε) * |Real.sin β - Real.sin α| - (q.2 - p.2) * s ≤ q.1 := by
  obtain ⟨c, s, S, hs, h⟩ := h
  refine ⟨s, hs, S.sin, ?_⟩
  have c0 : 0 ≤ c := by nlinarith [S.ge, (abs_nonneg s).trans S.sin]
  have h1 := neg_abs_le ((q.2 - p.2) * s)
  rw [abs_mul, abs_sub_comm q.2] at h1
  have h2 := mul_le_mul_of_nonneg_left S.le (sub_pos.2 hx).le
  have h3 := mul_le_mul hy S.sin (abs_nonneg _) (by norm_num)
  have h4 : 0 ≤ (1 / 2 - 3 / 4 * ε) * |Real.sin β - Real.sin α| := mul_nonneg (by linarith) (abs_nonneg _)
  have h5 := mul_nonneg (sub_pos.2 hx).le c0
  rcases abs_cases ((q.1 - p.1) * c + (q.2 - p.2) * s) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h <;> linarith

theorem wall_width {ε θ : ℝ} (hε' : ε ≤ 1 / 8) (h : |θ| ≤ ε) :
    1 / 2 + (1 / 2 - 3 / 4 * ε) * |Real.sin θ| ≤ (Real.cos θ + |Real.sin θ|) / 2 := by
  have S := small h
  have h1 := S.ge
  have h2 := S.sin
  have h3 := S.sq
  rw [← sq_abs (Real.sin θ)] at h3
  have h4 := abs_nonneg (Real.sin θ)
  have c0 : 0 ≤ Real.cos θ := by nlinarith
  nlinarith [mul_nonneg h4 (sub_nonneg.2 h2), mul_nonneg c0 (sub_nonneg.2 S.le)]

/-! ## Blocking corners -/

/-- The squares just below the line `y = Y` fill it from the left wall to `X`, those just above it from `X` to the
right wall `m + 1`. All of them stand at whole places. `x` and `y` are the lower left corners. -/
def HalfLines {ι : Type} (x y : ι → ℝ) (m X Y : ℕ) : Prop :=
  (∀ c : ℕ, c < X → ∃ i, x i = c ∧ y i < Y ∧ Y ≤ y i + 1) ∧
    ∀ c : ℕ, X ≤ c → c ≤ m → ∃ i, x i = c ∧ y i ≤ Y ∧ Y < y i + 1

/-- The grid corner `(X, Y)` blocks: `A` covers the points just to its lower left, `B` those just to its upper right,
and in each direction one of the two crosses the line through the corner or both half lines are filled. -/
def Blocks {ι : Type} (x y : ι → ℝ) (m X Y : ℕ) (A B : ι) : Prop :=
  ((1 ≤ X ∧ X ≤ m) ∧ 1 ≤ Y ∧ Y ≤ m) ∧ A ≠ B ∧
    ((x A < X ∧ X ≤ x A + 1) ∧ y A < Y ∧ Y ≤ y A + 1) ∧ ((x B ≤ X ∧ X < x B + 1) ∧ y B ≤ Y ∧ Y < y B + 1) ∧
    ((X < x A + 1 ∨ x B < X) ∨ HalfLines x y m X Y) ∧ ((Y < y A + 1 ∨ y B < Y) ∨ HalfLines y x m Y X)

/-- `n` upright squares with lower left corners `(x i, y i)` in side `m + 1` that do not overlap, with at most `m` in
every row and every column. -/
structure Upright1 {n : ℕ} (x y : Fin n → ℝ) (m : ℕ) : Prop where
  inside : ∀ i, (0 ≤ x i ∧ x i ≤ m) ∧ 0 ≤ y i ∧ y i ≤ m
  apart : ∀ i j, i ≠ j → 1 ≤ |x i - x j| ∨ 1 ≤ |y i - y j|
  rows : ∀ T : Finset (Fin n), (∀ i ∈ T, ∀ j ∈ T, |y i - y j| < 1) → T.card ≤ m
  columns : ∀ T : Finset (Fin n), (∀ i ∈ T, ∀ j ∈ T, |x i - x j| < 1) → T.card ≤ m

/-- Every arrangement of `k² - k - 1` upright squares in side `k`, with no full row or column, has a corner that
blocks, possibly after a reflection. Here `k = m + 1`. -/
def Cornered (m : ℕ) : Prop :=
  ∀ x y : Fin ((m + 1) * m - 1) → ℝ, Upright1 x y m →
    ∃ X Y A B, Blocks x y m X Y A B ∨ Blocks (fun i => m - x i) y m X Y A B

/-- Heights that differ by at most `d` are within `d / 2` of one height, given by the lowest or by the highest. -/
theorem range_mid {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℝ) {lam : ℝ}
    (h : ∀ a ∈ S, ∀ b ∈ S, f a - f b ≤ 2 * lam) :
    (∃ a ∈ S, ∀ q ∈ S, |f q - (f a + lam)| ≤ lam) ∧ ∃ a ∈ S, ∀ q ∈ S, |f q - (f a - lam)| ≤ lam := by
  obtain ⟨a, ha, ha'⟩ := exists_min_image S f hS
  obtain ⟨b, hb, hb'⟩ := exists_max_image S f hS
  refine ⟨⟨a, ha, fun q hq => ?_⟩, b, hb, fun q hq => ?_⟩ <;> rw [abs_le]
  · constructor <;> linarith [ha' q hq, h q hq a ha]
  · constructor <;> linarith [hb' q hq, h b hb q hq]

section Core

variable {n m X Y : ℕ} {L ε h : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} {vx vy : Fin n → ℝ} {A B : Fin n}

set_option maxHeartbeats 1000000 in
/-- The chain through a corner whose two squares are separated sideways. -/
theorem sideways (ε0 : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (h1 : h ≤ 1) (h0 : 0 ≤ h) (P : IsPacking n L p θ) (hθ : ∀ i, |θ i| ≤ ε)
    (Nx : Near (fun i => (p i).1) vx (2 * ε) h) (Ny : Near (fun i => (p i).2) vy (2 * ε) h)
    (hX : 1 ≤ X ∧ X ≤ m) (hA : (vx A < X ∧ X ≤ vx A + 1) ∧ vy A < Y ∧ Y ≤ vy A + 1)
    (hB : (vx B ≤ X ∧ X < vx B + 1) ∧ vy B ≤ Y ∧ Y < vy B + 1)
    (hW : (X < vx A + 1 ∨ vx B < X) ∨ HalfLines vx vy m X Y)
    (H : Side ε (p A) (p B) (θ A) (θ B)) : m + 1 - (h + 3 / 2 * ε) * ε ≤ L := by
  obtain ⟨⟨A1, A2⟩, A3, A4⟩ := hA
  obtain ⟨⟨B1, B2⟩, B3, B4⟩ := hB
  by_cases W : X < vx A + 1 ∨ vx B < X
  · refine (H.far hε' (Nx.close A B ?_) ((Ny.far A B ?_).trans (by linarith))).elim
    · rw [abs_lt]; rcases W with W | W <;> constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  obtain ⟨lo, hi⟩ := hW.resolve_left W
  rw [not_or, not_lt, not_lt] at W
  -- squares at the same place are the same
  have same : ∀ i j, |vx i - vx j| < 1 → |vy i - vy j| < 1 → i = j := fun i j a b => by
    by_contra hij
    have a' := Nx.close i j a
    have b' := Ny.close i j b
    rcases side_or hε' (hθ i) (hθ j) (P.disjoint i j hij) with s | s
    · exact s.far hε' a' (by linarith)
    · exact s.far hε' b' (by dsimp only at a' ⊢; linarith)
  have key : ∀ c : ℕ, ∃ i, c ≤ m → vx i = c ∧ (c < X → vy i < Y ∧ Y ≤ vy i + 1) ∧ (X ≤ c → vy i ≤ Y ∧ Y < vy i + 1) :=
    fun c => by
      rcases lt_or_ge c X with hc | hc
      · obtain ⟨i, a, b⟩ := lo c hc
        exact ⟨i, fun _ => ⟨a, fun _ => b, fun h => by omega⟩⟩
      · by_cases hm : c ≤ m
        · obtain ⟨i, a, b⟩ := hi c hc hm
          exact ⟨i, fun _ => ⟨a, fun h => by omega, fun _ => b⟩⟩
        · exact ⟨A, fun h => absurd h hm⟩
  choose σ hσ using key
  obtain ⟨Z, rfl⟩ : ∃ Z, X = Z + 1 := ⟨X - 1, by omega⟩
  push_cast at A1 A2 B1 B2 W
  have eA : σ Z = A := by
    obtain ⟨a, b, -⟩ := hσ Z (by omega)
    obtain ⟨b1, b2⟩ := b (by omega)
    apply same <;> rw [abs_lt] <;> constructor <;> linarith [W.1]
  have eB : σ (Z + 1) = B := by
    obtain ⟨a, -, b⟩ := hσ (Z + 1) (by omega)
    obtain ⟨b1, b2⟩ := b le_rfl
    push_cast at a
    apply same <;> rw [abs_lt] <;> constructor <;> linarith [W.2]
  -- heights on one half line are close
  have near : ∀ a b, a ≤ m → b ≤ m → (a < Z + 1 ∧ b < Z + 1 ∨ Z + 1 ≤ a ∧ Z + 1 ≤ b) →
      |(p (σ a)).2 - (p (σ b)).2| < 1 - 2 * ε := fun a b ha hb hab => by
    refine Ny.close _ _ ?_
    rw [abs_lt]
    rcases hab with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · have a2 := (hσ a ha).2.1 a1
      have b2 := (hσ b hb).2.1 b1
      constructor <;> linarith
    · have a2 := (hσ a ha).2.2 a1
      have b2 := (hσ b hb).2.2 b1
      constructor <;> linarith
  have cross : ∀ a b, a ≤ m → b ≤ m → a < Z + 1 → Z + 1 ≤ b → (p (σ b)).2 - (p (σ a)).2 ≤ 1 + h ∧
      (p (σ a)).2 - (p (σ b)).2 < 1 - 2 * ε := fun a b ha hb a1 b1 => by
    have a2 := (hσ a ha).2.1 a1
    have b2 := (hσ b hb).2.2 b1
    refine ⟨(abs_le.1 (Ny.far (σ b) (σ a) (by rw [abs_le]; constructor <;> linarith))).2, ?_⟩
    rcases lt_or_ge (vy (σ a)) (vy (σ b)) with e | e
    · have := Ny.mono _ _ e
      linarith
    · exact (abs_lt.1 (Ny.close (σ a) (σ b) (by rw [abs_lt]; constructor <;> linarith))).2
  have steps : ∀ q, ∃ s, q < m → (s = Real.sin (θ (σ q)) ∨ s = Real.sin (θ (σ (q + 1)))) ∧ |s| ≤ ε ∧
      (p (σ q)).1 + 1 + (1 / 2 - 3 / 4 * ε) * |Real.sin (θ (σ (q + 1))) - Real.sin (θ (σ q))| -
        ((p (σ (q + 1))).2 - (p (σ q)).2) * s ≤ (p (σ (q + 1))).1 := fun q => by
    by_cases hq : q < m
    swap
    · exact ⟨0, fun h => absurd h hq⟩
    have a := (hσ q hq.le).1
    have b := (hσ (q + 1) hq).1
    push_cast at b
    have right := Nx.mono (σ q) (σ (q + 1)) (by rw [a, b]; linarith)
    have wide := Nx.far (σ q) (σ (q + 1)) (by rw [a, b, abs_le]; constructor <;> linarith)
    by_cases e : q = Z
    · subst e
      have tall : |(p (σ q)).2 - (p (σ (q + 1))).2| ≤ 2 := by
        have := cross q (q + 1) hq.le hq (by omega) le_rfl
        rw [abs_le]; constructor <;> linarith
      have H' : Side ε (p (σ q)) (p (σ (q + 1))) (θ (σ q)) (θ (σ (q + 1))) := by rw [eA, eB]; exact H
      obtain ⟨s, s1, s2, s3⟩ := H'.step hε' right tall
      exact ⟨s, fun _ => ⟨s1, s2, s3⟩⟩
    · have tall := near q (q + 1) hq.le hq (by omega)
      have ne : σ q ≠ σ (q + 1) := fun h => by rw [h, b] at a; linarith
      rcases side_or hε' (hθ (σ q)) (hθ (σ (q + 1))) (P.disjoint _ _ ne) with s | s
      · obtain ⟨s, s1, s2, s3⟩ := s.step hε' right (by linarith)
        exact ⟨s, fun _ => ⟨s1, s2, s3⟩⟩
      · exact (s.far hε' tall (by dsimp only at wide ⊢; linarith)).elim
  choose r hr using steps
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = 1 / 2 - 3 / 4 * ε := ⟨_, rfl⟩
  obtain ⟨⟨a, a1, a2⟩, a', a1', a2'⟩ := range_mid (S := range (Z + 1)) (lam := lam) ⟨0, by simp⟩
    (fun q => (p (σ q)).2) fun a ha b hb => by
      rw [mem_range] at ha hb
      have := (abs_lt.1 (near a b (by omega) (by omega) (.inl ⟨ha, hb⟩))).2
      linarith
  obtain ⟨⟨b, b1, b2⟩, b', b1', b2'⟩ := range_mid (S := Icc (Z + 1) m) (lam := lam) ⟨m, by simp; omega⟩
    (fun q => (p (σ q)).2) fun a ha b hb => by
      rw [mem_Icc] at ha hb
      have := (abs_lt.1 (near a b (by omega) (by omega) (.inr ⟨ha.1, hb.1⟩))).2
      linarith
  rw [mem_range] at a1 a1'
  rw [mem_Icc] at b1 b1'
  have hrZ := (hr Z (by omega)).2.1
  have loss : ∃ c c', (∀ q < Z + 1, |(p (σ q)).2 - c| ≤ lam) ∧ (∀ q, Z + 1 ≤ q → q ≤ m → |(p (σ q)).2 - c'| ≤ lam) ∧
      (c' - c) * r Z ≤ (h + 3 / 2 * ε) * ε := by
    have l0 : 0 ≤ (h + 3 / 2 * ε) * ε := by positivity
    rcases le_total 0 (r Z) with e | e
    · refine ⟨_, _, fun q hq => a2 q (mem_range.2 hq), fun q h1 h2 => b2' q (mem_Icc.2 ⟨h1, h2⟩), ?_⟩
      have c1 := (cross a b' (by omega) b1'.2 a1 b1'.1).1
      rw [abs_of_nonneg e] at hrZ
      refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ h + 3 / 2 * ε) e).trans
        (mul_le_mul_of_nonneg_left hrZ (by linarith))
      linarith
    · refine ⟨_, _, fun q hq => a2' q (mem_range.2 hq), fun q h1 h2 => b2 q (mem_Icc.2 ⟨h1, h2⟩), ?_⟩
      have c1 := (cross a' b (by omega) b1.2 a1' b1.1).2
      exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) e).trans l0
  obtain ⟨c, c', l1, l2, l3⟩ := loss
  have w0 := wall_width hε' (hθ (σ 0))
  have wm := wall_width hε' (hθ (σ m))
  exact tilted_chain (X := Z + 1) (lam := lam) (by omega) hX.2 (x := fun q => (p (σ q)).1)
    (y := fun q => (p (σ q)).2) (t := fun q => Real.sin (θ (σ q))) (r := fun q => if q = 0 then 0 else r (q - 1))
    (by have := (wall (P.inside (σ 0))).1; rw [hlam]; linarith)
    (by have := (wall (P.inside (σ m))).2.1; rw [hlam]; linarith)
    (fun q hq => by simpa [hlam] using (hr q hq).2.2) (fun q hq => by simpa using (hr q hq).1) (by simp) l1 l2
    (by simpa using l3)

/-- A blocking corner bounds the side. -/
theorem corner_bound (ε0 : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (h1 : h ≤ 1) (h0 : 0 ≤ h) (P : IsPacking n L p θ)
    (hθ : ∀ i, |θ i| ≤ ε) (Nx : Near (fun i => (p i).1) vx (2 * ε) h) (Ny : Near (fun i => (p i).2) vy (2 * ε) h)
    (H : Blocks vx vy m X Y A B) : m + 1 - (h + 3 / 2 * ε) * ε ≤ L := by
  obtain ⟨⟨hX, hY⟩, hAB, hA, hB, hW, hT⟩ := H
  rcases side_or hε' (hθ A) (hθ B) (P.disjoint A B hAB) with s | s
  · exact sideways ε0 hε' h1 h0 P hθ Nx Ny hX hA hB hW s
  · exact sideways ε0 hε' h1 h0 (swap P) (fun i => by rw [abs_neg]; exact hθ i) Ny Nx hY ⟨hA.2, hA.1⟩ ⟨hB.2, hB.1⟩
      hT s

end Core

/-- The bound for angles within `ε` of 0, with `k = m + 1`. -/
theorem tilt_bound_aux {m : ℕ} (hm : 1 ≤ m) (C : Cornered m) {L ε : ℝ} (hε : 0 ≤ ε) (hkε : 9 * ((m : ℝ) + 1) * ε ≤ 1)
    {p : Fin ((m + 1) * m - 1) → ℝ × ℝ} {θ : Fin ((m + 1) * m - 1) → ℝ} (P : IsPacking _ L p θ)
    (hθ : ∀ i, |θ i| ≤ ε) : m + 1 - (9 * (m + 1) + 5) / 4 * ε ^ 2 ≤ L := by
  rcases le_or_gt ((m : ℝ) + 1) L with hL | hL
  · nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (9 * (m + 1) + 5) / 4) (sq_nonneg ε)]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmε : 0 ≤ (m : ℝ) * ε := by positivity
  have hε' : ε ≤ 1 / 18 := by nlinarith
  have sm := fun i => small (hθ i)
  have hε2 : ε ^ 2 ≤ ε / 18 := by nlinarith
  have hc : ∀ i, 0 < Real.cos (θ i) := fun i => by linarith [(sm i).ge]
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - 9 / 8 * ε := ⟨_, rfl⟩
  have hwc : ∀ i, w ≤ Real.cos (θ i) * (1 - |Real.sin (θ i)|) := fun i => by
    have h1 := (sm i).ge
    have h2 := (sm i).sin
    have h3 : (1 - ε ^ 2 / 2) * (1 - ε) ≤ Real.cos (θ i) * (1 - |Real.sin (θ i)|) :=
      mul_le_mul h1 (by linarith) (by linarith) (hc i).le
    nlinarith [mul_nonneg hε (sq_nonneg ε)]
  obtain ⟨η, hη⟩ : ∃ η, η = 9 / 8 * (m * ε) := ⟨_, rfl⟩
  have card : Fintype.card (Fin ((m + 1) * m - 1)) + 1 = (m + 1) * m := by
    have : 1 ≤ (m + 1) * m := Nat.mul_pos (by omega) hm
    rw [Fintype.card_fin]; omega
  have hd1 : ∀ T : Finset (Fin ((m + 1) * m - 1)), (∀ i ∈ T, ∀ j ∈ T, (p i).1 - (p j).1 < w) → T.card ≤ m :=
    depthX P hL hc hwc
  have hd2 : ∀ T : Finset (Fin ((m + 1) * m - 1)), (∀ i ∈ T, ∀ j ∈ T, (p i).2 - (p j).2 < w) → T.card ≤ m :=
    depthY P hL hc hwc
  have key : ∀ u : Fin ((m + 1) * m - 1) → ℝ, (∀ i, 1 / 2 ≤ u i ∧ u i ≤ L - 1 / 2) →
      (∀ T : Finset (Fin ((m + 1) * m - 1)), (∀ i ∈ T, ∀ j ∈ T, u i - u j < w) → T.card ≤ m) →
      ∃ v : Fin ((m + 1) * m - 1) → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ m) ∧ Near u v (2 * ε) (2 * η + 2 * ε) := fun u hu hd => by
    obtain ⟨v, v1, N⟩ := levels (m := m) (w := w) (η := η) (δ := 2 * ε) (by linarith) (by linarith) (by linarith)
      (by rw [hw, hη]; linarith) (by linarith) (by linarith) (by linarith) card (fun i => u i - 1 / 2)
      (fun i => by linarith [(hu i).1]) (fun i => by linarith [(hu i).2]) fun T hT => hd T fun i hi j hj => by
        have := hT i hi j hj
        linarith
    exact ⟨v, v1, fun i j H => by simpa using N.close i j H, fun i j H => by simpa using N.far i j H,
      fun i j H => by simpa using N.mono i j H⟩
  obtain ⟨vx, x1, Nx⟩ := key _ (fun i => (centre_in (P.inside i)).1) hd1
  obtain ⟨vy, y1, Ny⟩ := key _ (fun i => (centre_in (P.inside i)).2) hd2
  have U : Upright1 vx vy m := by
    refine ⟨fun i => ⟨x1 i, y1 i⟩, fun i j hij => ?_, fun T hT => hd2 T fun i hi j hj => ?_,
      fun T hT => hd1 T fun i hi j hj => ?_⟩
    · by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      have a := Nx.close i j hcon.1
      have b := Ny.close i j hcon.2
      rcases side_or (by linarith) (hθ i) (hθ j) (P.disjoint i j hij) with s | s
      · exact s.far (by linarith) a (by linarith)
      · exact s.far (by linarith) b (by dsimp only at a ⊢; linarith)
    · have := (abs_lt.1 (Ny.close i j (hT i hi j hj))).2
      linarith
    · have := (abs_lt.1 (Nx.close i j (hT i hi j hj))).2
      linarith
  have fin : m + 1 - (2 * η + 2 * ε + 3 / 2 * ε) * ε ≤ L := by
    obtain ⟨X, Y, A, B, H | H⟩ := C vx vy U
    · exact corner_bound hε (by linarith) (by linarith) (by linarith) P hθ Nx Ny H
    · exact corner_bound hε (by linarith) (by linarith) (by linarith) (mirror P)
        (fun i => by rw [abs_neg]; exact hθ i) (Nx.flip L m) Ny H
  rw [hη] at fin
  linarith

/-- **How much small tilts can gain at most.** If `k² - k - 1` unit squares, each within `ε` of upright up to quarter
turns, fit in side `L`, and `9 k ε ≤ 1`, then `L ≥ k - (9 k + 5) / 4 · ε²`. This assumes `Cornered`: every arrangement of
`k² - k - 1` upright squares in side `k` has a blocking corner. -/
theorem tilt_bound {k : ℕ} (hk : 2 ≤ k) (C : Cornered (k - 1)) {L ε : ℝ} (hε : 0 ≤ ε) (hkε : 9 * k * ε ≤ 1)
    {p : Fin (k * (k - 1) - 1) → ℝ × ℝ} {θ : Fin (k * (k - 1) - 1) → ℝ} (P : IsPacking (k * (k - 1) - 1) L p θ)
    (hθ : ∀ i, ∃ z : ℤ, |θ i - z * (Real.pi / 2)| ≤ ε) : k - (9 * k + 5) / 4 * ε ^ 2 ≤ L := by
  choose z hz using hθ
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  push_cast at hkε ⊢
  exact tilt_bound_aux (by omega) C hε hkε (turn P fun i => -z i) (untilt hz)

end Theory
