import Theory.Rows
import Theory.Contact
import Theory.Quarter

/-!
# `k² - k` nearly upright squares

If `k² - k` unit squares, each tilted by at most `ε ≤ 1 / (9 k)`, fit in a square of side `L`, then
`L ≥ k - 3 k² ε²`. This holds for every `k ≥ 2`, with the constant given. The proof counts, without a limit.
-/

namespace Theory

open Sq26 Finset

/-- Along a run of touching squares from a wall, the tilts push the positions away from it. -/
theorem chain {ι : Type} (g s : ι → ℝ) (F : ℕ → ι → Prop) (η e : ℝ) (N : ℕ)
    (base : ∀ i, F 0 i → 1 / 2 + |s i| / 2 - e ≤ g i)
    (step : ∀ c < N, ∀ i j, F c i → F (c + 1) j → g i + 1 + |s i - s j| / 2 - η ≤ g j)
    (filled : ∀ c < N, ∃ i, F c i) :
    ∀ c ≤ N, ∀ i, F c i → c + 1 / 2 + |s i| / 2 - e - c * η ≤ g i := by
  intro c
  induction c with
  | zero => intro _ i hi; have := base i hi; push_cast; linarith
  | succ c ih =>
    intro hc j hj
    obtain ⟨i, hi⟩ := filled c (by omega)
    have h1 := ih (by omega) i hi
    have h2 := step c (by omega) i j hi hj
    have h3 := abs_sub_abs_le_abs_sub (s j) (s i)
    rw [abs_sub_comm (s j)] at h3
    push_cast
    linarith

/-- **Result 3.** `k² - k` nearly upright squares in a side `L < k` lie near the cells of a `k` by `k`
grid with one hole in each row and column. Here `k = m + 1`, the tilts are at most `ε ≤ 1 / (9 k)`,
square `i` belongs to column `C i` and row `R i`, and its centre is within `9 k ε / 8` of the centre
of that cell in both directions. Row `r` has its hole in column `v r`, and column `c` in row `h c`. -/
theorem grid {n m : ℕ} (hn : n = (m + 1) * m) (hm : 1 ≤ m) {L ε : ℝ} (hε : 0 ≤ ε)
    (hkε : 9 * ((m : ℝ) + 1) * ε ≤ 1) (hL : L < m + 1) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) (hθ : ∀ i, |θ i| ≤ ε) :
    ∃ (C R : Fin n → ℕ) (h v : ℕ → ℕ), Holes (m + 1) h v ∧
      (∀ i, C i < m + 1 ∧ R i < m + 1 ∧ C i ≠ v (R i)) ∧
      (∀ i, |(p i).1 - (C i + 1 / 2)| ≤ 9 / 8 * ((m + 1) * ε) ∧
        |(p i).2 - (R i + 1 / 2)| ≤ 9 / 8 * ((m + 1) * ε)) ∧
      (∀ i j, C i = C j → R i = R j → i = j) ∧
      ∀ c < m + 1, ∀ r < m + 1, c ≠ v r → ∃ i, C i = c ∧ R i = r := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmε : 0 ≤ (m : ℝ) * ε := by positivity
  have hε' : ε ≤ 1 / 18 := by nlinarith
  have hε2 : ε ^ 2 ≤ ε / 18 := by nlinarith
  have sm := fun i => small (hθ i)
  have hc : ∀ i, 0 < Real.cos (θ i) := fun i => by nlinarith [(sm i).ge]
  set w : ℝ := 1 - 9 / 8 * ε with hw
  have hwc : ∀ i, w ≤ Real.cos (θ i) * (1 - |Real.sin (θ i)|) := fun i => by
    have h1 := (sm i).ge
    have h2 := (sm i).sin
    have h3 : (1 - ε ^ 2 / 2) * (1 - ε) ≤ Real.cos (θ i) * (1 - |Real.sin (θ i)|) :=
      mul_le_mul h1 (by linarith) (by linarith) (hc i).le
    nlinarith [mul_nonneg hε (sq_nonneg ε)]
  have hhalf : ∀ i, 1 ≤ Real.cos (θ i) + |Real.sin (θ i)| := fun i => by
    have h1 := (sm i).sq
    have h2 := (sm i).le
    have h3 := abs_nonneg (Real.sin (θ i))
    have h4 := sq_abs (Real.sin (θ i))
    nlinarith [hc i, mul_nonneg (hc i).le h3]
  have hin : ∀ i, (1 / 2 ≤ (p i).1 ∧ (p i).1 ≤ L - 1 / 2) ∧
      (1 / 2 ≤ (p i).2 ∧ (p i).2 ≤ L - 1 / 2) := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := wall (P.inside i)
    have := hhalf i
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  -- rows and columns
  have hw0 : 0 < w := by rw [hw]; linarith
  have hw1 : w ≤ 1 := by rw [hw]; linarith
  have hwm : ((m : ℝ) + 1) * (1 - w) < 1 := by rw [hw]; nlinarith
  obtain ⟨R, hR, hRd, hR'⟩ := rows hw0 hw1 hwm hL.le (by simp [hn]) (fun i => (p i).2)
    (fun i => (hin i).2) (depthY P hL hc hwc)
  obtain ⟨C, hC, hCd, hC'⟩ := rows hw0 hw1 hwm hL.le (by simp [hn]) (fun i => (p i).1)
    (fun i => (hin i).1) (depthX P hL hc hwc)
  set D : ℝ := ((m : ℝ) + 1) * (1 - w) with hD
  have hDe : D = 9 / 8 * ((m + 1) * ε) := by rw [hD, hw]; ring
  have hD0 : 0 ≤ D := by rw [hDe]; positivity
  have hD1 : D ≤ 1 / 8 := by rw [hDe]; linarith
  have hε8 : ε ≤ 1 / 8 := by linarith
  -- the step between two squares, compared with the step between their cells
  have near : ∀ i j, |(p j).1 - (p i).1 - ((C j : ℝ) - C i)| ≤ 2 * D ∧
      |(p j).2 - (p i).2 - ((R j : ℝ) - R i)| ≤ 2 * D := fun i j => by
    have a1 := abs_le.1 (hCd i); have a2 := abs_le.1 (hCd j)
    have a3 := abs_le.1 (hRd i); have a4 := abs_le.1 (hRd j)
    constructor <;> rw [abs_le] <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have sep : ∀ i j, i ≠ j → Sep ε (Real.sin (θ i)) (Real.sin (θ j)) ((p j).1 - (p i).1)
      ((p j).2 - (p i).2) := fun i j hij => apart hε hε8 (hθ i) (hθ j) (P.disjoint i j hij)
  have hinj : ∀ i j, C i = C j → R i = R j → i = j := fun i j h1 h2 => by
    by_contra hij
    obtain ⟨n1, n2⟩ := near i j
    rw [h1, sub_self] at n1
    rw [h2, sub_self] at n2
    exact not_same hε hε8 hD0 hD1 (sep i j hij) n1 n2
  obtain ⟨h, v, H, empty, fill⟩ := cells hC hR hinj hC' hR'
  exact ⟨C, R, h, v, H, fun i => ⟨hC i, hR i, empty i⟩,
    fun i => ⟨hDe ▸ hCd i, hDe ▸ hRd i⟩, hinj, fill⟩

set_option maxHeartbeats 1000000 in
/-- The bound for angles within `ε` of 0, with `k = m + 1`. -/
theorem stuck {n m : ℕ} (hn : n = (m + 1) * m) (hm : 1 ≤ m) {L ε : ℝ} (hε : 0 ≤ ε)
    (hkε : 9 * ((m : ℝ) + 1) * ε ≤ 1) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) (hθ : ∀ i, |θ i| ≤ ε) :
    (m : ℝ) + 1 - 3 * ((m : ℝ) + 1) ^ 2 * ε ^ 2 ≤ L := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_contra hcon
  rw [not_le] at hcon
  have hmε : 0 ≤ (m : ℝ) * ε := by positivity
  have hε' : ε ≤ 1 / 18 := by nlinarith
  have hε2 : ε ^ 2 ≤ ε / 18 := by nlinarith
  have hL : L < m + 1 := by nlinarith [mul_nonneg (sq_nonneg ((m : ℝ) + 1)) (sq_nonneg ε)]
  have sm := fun i => small (hθ i)
  have hc : ∀ i, 0 < Real.cos (θ i) := fun i => by nlinarith [(sm i).ge]
  obtain ⟨C, R, h, v, H, cell, close, -, fill⟩ := grid hn hm hε hkε hL P hθ
  have hC := fun i => (cell i).1
  have hR := fun i => (cell i).2.1
  set D : ℝ := 9 / 8 * ((m + 1) * ε) with hDe
  have hCd := fun i => (close i).1
  have hRd := fun i => (close i).2
  have hD0 : 0 ≤ D := by rw [hDe]; positivity
  have hD1 : D ≤ 1 / 8 := by rw [hDe]; linarith
  have hε8 : ε ≤ 1 / 8 := by linarith
  -- walls
  have hwall : ∀ i, 1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 ≤ (p i).1 ∧
      1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 ≤ L - (p i).1 ∧
      1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 ≤ (p i).2 ∧
      1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 ≤ L - (p i).2 := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := wall (P.inside i)
    have := (sm i).ge
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  -- the step between two squares, compared with the step between their cells
  have near : ∀ i j, |(p j).1 - (p i).1 - ((C j : ℝ) - C i)| ≤ 2 * D ∧
      |(p j).2 - (p i).2 - ((R j : ℝ) - R i)| ≤ 2 * D := fun i j => by
    have a1 := abs_le.1 (hCd i); have a2 := abs_le.1 (hCd j)
    have a3 := abs_le.1 (hRd i); have a4 := abs_le.1 (hRd j)
    constructor <;> rw [abs_le] <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have sep : ∀ i j, i ≠ j → Sep ε (Real.sin (θ i)) (Real.sin (θ j)) ((p j).1 - (p i).1)
      ((p j).2 - (p i).2) := fun i j hij => apart hε hε8 (hθ i) (hθ j) (P.disjoint i j hij)
  set η := slack D ε with hη
  -- contacts
  have besideX : ∀ i j, C j = C i + 1 → R j = R i →
      1 + |Real.sin (θ i) - Real.sin (θ j)| / 2 - η ≤ (p j).1 - (p i).1 := fun i j h1 h2 => by
    obtain ⟨n1, n2⟩ := near i j
    rw [h1, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at n1
    rw [h2, sub_self] at n2
    exact beside hε hε8 hD0 hD1 (sep i j (by rintro rfl; omega)) n1 n2
  have aboveY : ∀ i j, C j = C i → R j = R i + 1 →
      1 + |Real.sin (θ i) - Real.sin (θ j)| / 2 - η ≤ (p j).2 - (p i).2 := fun i j h1 h2 => by
    obtain ⟨n1, n2⟩ := near i j
    rw [h1, sub_self] at n1
    rw [h2, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at n2
    exact above hε hε8 hD0 hD1 (sep i j (by rintro rfl; omega)) n1 n2
  have fillC : ∀ c < m + 1, ∀ r < m + 1, r ≠ h c → ∃ i, C i = c ∧ R i = r := fun c hc r hr hne =>
    fill c hc r hr fun he => hne (by rw [he, (H.row r hr).2])
  -- runs from the four walls
  have left : ∀ i, C i < v (R i) →
      (C i : ℝ) + 1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 - C i * η ≤ (p i).1 := fun i hi => by
    refine chain (fun i => (p i).1) (fun i => Real.sin (θ i)) (fun c j => C j = c ∧ R j = R i) η _
      (C i) (fun j _ => (hwall j).1) ?_ ?_ (C i) le_rfl i ⟨rfl, rfl⟩
    · rintro c - a b ⟨a1, a2⟩ ⟨b1, b2⟩
      have := besideX a b (by omega) (by omega)
      linarith
    · intro c hc
      exact fill c (by have := hC i; omega) _ (hR i) (by omega)
  have right : ∀ i, v (R i) < C i →
      ((m - C i : ℕ) : ℝ) + 1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 - ((m - C i : ℕ) : ℝ) * η ≤
        L - (p i).1 := fun i hi => by
    have hCi := hC i
    refine chain (fun i => L - (p i).1) (fun i => Real.sin (θ i))
      (fun c j => C j + c = m ∧ R j = R i) η _
      (m - C i) (fun j _ => (hwall j).2.1) ?_ ?_ (m - C i) le_rfl i ⟨by omega, rfl⟩
    · rintro c - a b ⟨a1, a2⟩ ⟨b1, b2⟩
      have := besideX b a (by omega) (by omega)
      rw [abs_sub_comm] at this
      linarith
    · intro c hc
      obtain ⟨j, h1, h2⟩ := fill (m - c) (by omega) _ (hR i) (by omega)
      exact ⟨j, by omega, h2⟩
  have low : ∀ i, R i < h (C i) →
      (R i : ℝ) + 1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 - R i * η ≤ (p i).2 := fun i hi => by
    refine chain (fun i => (p i).2) (fun i => Real.sin (θ i)) (fun c j => R j = c ∧ C j = C i) η _
      (R i) (fun j _ => (hwall j).2.2.1) ?_ ?_ (R i) le_rfl i ⟨rfl, rfl⟩
    · rintro c - a b ⟨a1, a2⟩ ⟨b1, b2⟩
      have := aboveY a b (by omega) (by omega)
      linarith
    · intro c hc
      obtain ⟨j, h1, h2⟩ := fillC _ (hC i) c (by have := hR i; omega) (by omega)
      exact ⟨j, h2, h1⟩
  have high : ∀ i, h (C i) < R i →
      ((m - R i : ℕ) : ℝ) + 1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 - ((m - R i : ℕ) : ℝ) * η ≤
        L - (p i).2 := fun i hi => by
    have hRi := hR i
    refine chain (fun i => L - (p i).2) (fun i => Real.sin (θ i))
      (fun c j => R j + c = m ∧ C j = C i) η _
      (m - R i) (fun j _ => (hwall j).2.2.2) ?_ ?_ (m - R i) le_rfl i ⟨by omega, rfl⟩
    · rintro c - a b ⟨a1, a2⟩ ⟨b1, b2⟩
      have := aboveY b a (by omega) (by omega)
      rw [abs_sub_comm] at this
      linarith
    · intro c hc
      obtain ⟨j, h1, h2⟩ := fillC _ (hC i) (m - c) (by omega) (by omega)
      exact ⟨j, by omega, h1⟩
  -- the total error
  have hη' : η = 9 / 4 * ((m + 1) * ε ^ 2) + 3 / 2 * ε ^ 2 := by
    rw [hη, slack, hDe]; ring
  have total : ε ^ 2 / 2 + m * η ≤ 3 * ((m : ℝ) + 1) ^ 2 * ε ^ 2 := by
    rw [hη']
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) (sq_nonneg ε),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith : (0 : ℝ) ≤ m)) (sq_nonneg ε)]
  obtain ⟨c, r, hc1, hr1, hop⟩ := exists_opposingPair (by omega) H
  rcases hop with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩
  · obtain ⟨i, i1, i2⟩ := fill c (by omega) r (by omega) (by omega)
    obtain ⟨j, j1, j2⟩ := fill (c + 1) hc1 (r + 1) hr1 (by omega)
    have a1 := left i (by rw [i1, i2]; exact o1)
    have a2 := low i (by rw [i1, i2]; exact o2)
    have b1 := right j (by rw [j1, j2]; exact o3)
    have b2 := high j (by rw [j1, j2]; exact o4)
    rw [j1, Nat.cast_sub (by omega)] at b1
    rw [j2, Nat.cast_sub (by omega)] at b2
    rw [i1] at a1
    rw [i2] at a2
    push_cast at b1 b2
    obtain ⟨n1, n2⟩ := near i j
    rw [i1, j1, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at n1
    rw [i2, j2, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at n2
    have t1 := abs_le.1 (le_refl |Real.sin (θ i)|)
    have t2 := abs_le.1 (le_refl |Real.sin (θ j)|)
    rcases corner hε hε8 hD0 hD1 (sep i j (by rintro rfl; omega)) n1 n2 with q | q <;>
      nlinarith [t1.1, t1.2, t2.1, t2.2]
  · obtain ⟨i, i1, i2⟩ := fill (c + 1) hc1 r (by omega) (by omega)
    obtain ⟨j, j1, j2⟩ := fill c (by omega) (r + 1) hr1 (by omega)
    have a1 := right i (by rw [i1, i2]; exact o1)
    have a2 := low i (by rw [i1, i2]; exact o2)
    have b1 := left j (by rw [j1, j2]; exact o3)
    have b2 := high j (by rw [j1, j2]; exact o4)
    rw [i1, Nat.cast_sub (by omega)] at a1
    rw [j2, Nat.cast_sub (by omega)] at b2
    rw [j1] at b1
    rw [i2] at a2
    push_cast at a1 b2
    obtain ⟨n1, n2⟩ := near i j
    rw [i1, j1, Nat.cast_add, Nat.cast_one, sub_add_cancel_left] at n1
    rw [i2, j2, Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at n2
    have t1 := abs_le.1 (le_refl |Real.sin (θ i)|)
    have t2 := abs_le.1 (le_refl |Real.sin (θ j)|)
    rcases corner' hε hε8 hD0 hD1 (sep i j (by rintro rfl; omega)) n1 n2 with q | q <;>
      nlinarith [t1.1, t1.2, t2.1, t2.2]

theorem untilt {n : ℕ} {ε : ℝ} {θ : Fin n → ℝ} {z : Fin n → ℤ}
    (h : ∀ i, |θ i - z i * (Real.pi / 2)| ≤ ε) (i : Fin n) :
    |θ i + ((-z i : ℤ) : ℝ) * (Real.pi / 2)| ≤ ε := by
  have e : θ i + ((-z i : ℤ) : ℝ) * (Real.pi / 2) = θ i - z i * (Real.pi / 2) := by push_cast; ring
  rw [e]; exact h i

/-- **Result 3**, for squares within `ε` of upright up to quarter turns. -/
theorem near_grid {k : ℕ} (hk : 2 ≤ k) {L ε : ℝ} (hε : 0 ≤ ε) (hkε : 9 * k * ε ≤ 1) (hL : L < k)
    {p : Fin (k * (k - 1)) → ℝ × ℝ} {θ : Fin (k * (k - 1)) → ℝ}
    (P : IsPacking (k * (k - 1)) L p θ) (hθ : ∀ i, ∃ z : ℤ, |θ i - z * (Real.pi / 2)| ≤ ε) :
    ∃ (C R : Fin (k * (k - 1)) → ℕ) (h v : ℕ → ℕ), Holes k h v ∧
      (∀ i, C i < k ∧ R i < k ∧ C i ≠ v (R i)) ∧
      (∀ i, |(p i).1 - (C i + 1 / 2)| ≤ 9 / 8 * (k * ε) ∧
        |(p i).2 - (R i + 1 / 2)| ≤ 9 / 8 * (k * ε)) ∧
      (∀ i j, C i = C j → R i = R j → i = j) ∧
      ∀ c < k, ∀ r < k, c ≠ v r → ∃ i, C i = c ∧ R i = r := by
  choose z hz using hθ
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  push_cast at hkε hL ⊢
  exact grid rfl (by omega) hε hkε hL (turn P fun i => -z i) (untilt hz)

/-- **Main theorem.** If `k² - k` unit squares fit in side `L`, and each is within `ε` of upright up
to quarter turns, with `9 k ε ≤ 1`, then `L ≥ k - 3 k² ε²`. -/
theorem side_ge {k : ℕ} (hk : 2 ≤ k) {L ε : ℝ} (hε : 0 ≤ ε) (hkε : 9 * k * ε ≤ 1)
    {p : Fin (k * (k - 1)) → ℝ × ℝ} {θ : Fin (k * (k - 1)) → ℝ}
    (P : IsPacking (k * (k - 1)) L p θ) (hθ : ∀ i, ∃ z : ℤ, |θ i - z * (Real.pi / 2)| ≤ ε) :
    k - 3 * k ^ 2 * ε ^ 2 ≤ L := by
  choose z hz using hθ
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  push_cast at hkε ⊢
  exact stuck rfl (by omega) hε hkε (turn P fun i => -z i) (untilt hz)

/-- The first-order form: `L ≥ k - o(ε)`. -/
theorem first_order {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) :
    ∃ ε₀ > 0, ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ (L : ℝ) (p : Fin (k * (k - 1)) → ℝ × ℝ)
      (θ : Fin (k * (k - 1)) → ℝ), IsPacking (k * (k - 1)) L p θ →
      (∀ i, ∃ z : ℤ, |θ i - z * (Real.pi / 2)| ≤ ε) → k - a * ε ≤ L := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨min (1 / (9 * k)) (a / (3 * k ^ 2)), by positivity, fun ε h0 h1 L p θ P hθ => ?_⟩
  have h2 := h1.trans (min_le_left _ _)
  have h3 := h1.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2 h3
  have := side_ge hk h0 (by linarith) P hθ
  nlinarith [mul_le_mul_of_nonneg_right h3 h0]

end Theory
