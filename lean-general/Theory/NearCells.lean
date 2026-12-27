import Theory.Stuck
import Theory.Extra

/-!
# Result 6: grids with few holes and squares near the cells

`near_cells`: a blocked pattern (a full row or column, or an opposing pair) keeps the side from
falling by more than a small error, when each square is near the cell it fills.

`one_extra_hole`: for `k ≥ 8` this covers every arrangement of `k² - k - 1` squares near cells.
-/

namespace Theory

open Sq26 Finset

set_option maxHeartbeats 1000000 in
/-- Squares with tilts at most `ε`, each within `D` of the centre of a filled cell, for a blocked
pattern `H` of holes in the grid of size `m + 1`. -/
theorem near_cells {n m : ℕ} {L ε D : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 8) (hD0 : 0 ≤ D)
    (hD1 : D ≤ 1 / 8) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hθ : ∀ i, |θ i| ≤ ε) {C R : Fin n → ℕ} (cell : ∀ i, C i < m + 1 ∧ R i < m + 1)
    (close : ∀ i, |(p i).1 - (C i + 1 / 2)| ≤ D ∧ |(p i).2 - (R i + 1 / 2)| ≤ D)
    {H : Finset (ℕ × ℕ)} (B : Blocked (m + 1) H)
    (fill : ∀ c < m + 1, ∀ r < m + 1, (c, r) ∉ H → ∃ i, C i = c ∧ R i = r) :
    (m : ℝ) + 1 - (ε ^ 2 / 2 + m * slack D ε) ≤ L := by
  have sm := fun i => small (hθ i)
  have hwall : ∀ i, 1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 ≤ (p i).1 ∧
      1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 ≤ L - (p i).1 ∧
      1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 ≤ (p i).2 ∧
      1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 ≤ L - (p i).2 := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := wall (P.inside i)
    have := (sm i).ge
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have near : ∀ i j, |(p j).1 - (p i).1 - ((C j : ℝ) - C i)| ≤ 2 * D ∧
      |(p j).2 - (p i).2 - ((R j : ℝ) - R i)| ≤ 2 * D := fun i j => by
    have a1 := abs_le.1 (close i).1; have a2 := abs_le.1 (close j).1
    have a3 := abs_le.1 (close i).2; have a4 := abs_le.1 (close j).2
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have sep : ∀ i j, i ≠ j → Sep ε (Real.sin (θ i)) (Real.sin (θ j)) ((p j).1 - (p i).1)
      ((p j).2 - (p i).2) := fun i j hij => apart hε hε8 (hθ i) (hθ j) (P.disjoint i j hij)
  set η := slack D ε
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
  -- runs from the four walls
  have left : ∀ i, (∀ c ≤ C i, (c, R i) ∉ H) →
      (C i : ℝ) + 1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 - C i * η ≤ (p i).1 := fun i hi => by
    refine chain (fun i => (p i).1) (fun i => Real.sin (θ i)) (fun c j => C j = c ∧ R j = R i) η _
      (C i) (fun j _ => (hwall j).1) ?_ ?_ (C i) le_rfl i ⟨rfl, rfl⟩
    · rintro c - a b ⟨a1, a2⟩ ⟨b1, b2⟩
      have := besideX a b (by omega) (by omega)
      linarith
    · intro c hc
      exact fill c (by have := (cell i).1; omega) _ (cell i).2 (hi c (by omega))
  have right : ∀ i, (∀ c, C i ≤ c → (c, R i) ∉ H) →
      ((m - C i : ℕ) : ℝ) + 1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 - ((m - C i : ℕ) : ℝ) * η ≤
        L - (p i).1 := fun i hi => by
    have hCi := (cell i).1
    refine chain (fun i => L - (p i).1) (fun i => Real.sin (θ i))
      (fun c j => C j + c = m ∧ R j = R i) η _
      (m - C i) (fun j _ => (hwall j).2.1) ?_ ?_ (m - C i) le_rfl i ⟨by omega, rfl⟩
    · rintro c - a b ⟨a1, a2⟩ ⟨b1, b2⟩
      have := besideX b a (by omega) (by omega)
      rw [abs_sub_comm] at this
      linarith
    · intro c hc
      obtain ⟨j, h1, h2⟩ := fill (m - c) (by omega) _ (cell i).2 (hi _ (by omega))
      exact ⟨j, by omega, h2⟩
  have low : ∀ i, (∀ r ≤ R i, (C i, r) ∉ H) →
      (R i : ℝ) + 1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 - R i * η ≤ (p i).2 := fun i hi => by
    refine chain (fun i => (p i).2) (fun i => Real.sin (θ i)) (fun c j => R j = c ∧ C j = C i) η _
      (R i) (fun j _ => (hwall j).2.2.1) ?_ ?_ (R i) le_rfl i ⟨rfl, rfl⟩
    · rintro c - a b ⟨a1, a2⟩ ⟨b1, b2⟩
      have := aboveY a b (by omega) (by omega)
      linarith
    · intro r hr
      obtain ⟨j, h1, h2⟩ := fill _ (cell i).1 r (by have := (cell i).2; omega) (hi r (by omega))
      exact ⟨j, h2, h1⟩
  have high : ∀ i, (∀ r, R i ≤ r → (C i, r) ∉ H) →
      ((m - R i : ℕ) : ℝ) + 1 / 2 + |Real.sin (θ i)| / 2 - ε ^ 2 / 4 - ((m - R i : ℕ) : ℝ) * η ≤
        L - (p i).2 := fun i hi => by
    have hRi := (cell i).2
    refine chain (fun i => L - (p i).2) (fun i => Real.sin (θ i))
      (fun c j => R j + c = m ∧ C j = C i) η _
      (m - R i) (fun j _ => (hwall j).2.2.2) ?_ ?_ (m - R i) le_rfl i ⟨by omega, rfl⟩
    · rintro c - a b ⟨a1, a2⟩ ⟨b1, b2⟩
      have := aboveY b a (by omega) (by omega)
      rw [abs_sub_comm] at this
      linarith
    · intro r hr
      obtain ⟨j, h1, h2⟩ := fill _ (cell i).1 (m - r) (by omega) (hi _ (by omega))
      exact ⟨j, by omega, h1⟩
  rcases B with ⟨r, hr, h⟩ | ⟨c, hc, h⟩ | ⟨c, hc1, r, hr1, h | h⟩
  · -- a full row
    obtain ⟨i, i1, i2⟩ := fill m (by omega) r hr fun hh => h _ hh rfl
    have a1 := left i fun c _ hh => h _ hh i2
    have a2 := (hwall i).2.1
    have a3 := abs_nonneg (Real.sin (θ i))
    rw [i1] at a1
    linarith
  · -- a full column
    obtain ⟨i, i1, i2⟩ := fill c hc m (by omega) fun hh => h _ hh rfl
    have a1 := low i fun r _ hh => h _ hh i1
    have a2 := (hwall i).2.2.2
    have a3 := abs_nonneg (Real.sin (θ i))
    rw [i2] at a1
    linarith
  · -- an opposing pair, the second square up and to the right
    simp only [clearUp] at h
    obtain ⟨i, i1, i2⟩ := fill c (by omega) r (by omega) fun hh => by have := h _ hh; dsimp only at this; omega
    obtain ⟨j, j1, j2⟩ := fill (c + 1) (by omega) (r + 1) (by omega) fun hh => by
      have := h _ hh; dsimp only at this; omega
    have a1 := left i fun a ha hh => by have := h _ hh; dsimp only at this; omega
    have a2 := low i fun a ha hh => by have := h _ hh; dsimp only at this; omega
    have b1 := right j fun a ha hh => by have := h _ hh; dsimp only at this; omega
    have b2 := high j fun a ha hh => by have := h _ hh; dsimp only at this; omega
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
      linarith [t1.1, t1.2, t2.1, t2.2]
  · -- an opposing pair, the second square up and to the left
    simp only [clearDown] at h
    obtain ⟨i, i1, i2⟩ := fill (c + 1) (by omega) r (by omega) fun hh => by
      have := h _ hh; dsimp only at this; omega
    obtain ⟨j, j1, j2⟩ := fill c (by omega) (r + 1) (by omega) fun hh => by
      have := h _ hh; dsimp only at this; omega
    have a1 := right i fun a ha hh => by have := h _ hh; dsimp only at this; omega
    have a2 := low i fun a ha hh => by have := h _ hh; dsimp only at this; omega
    have b1 := left j fun a ha hh => by have := h _ hh; dsimp only at this; omega
    have b2 := high j fun a ha hh => by have := h _ hh; dsimp only at this; omega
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
      linarith [t1.1, t1.2, t2.1, t2.2]

/-- **Result 6 for one extra hole.** For `k ≥ 8`, take at least `k² - k - 1` squares in side `L`, with
tilts at most `ε` up to quarter turns, each within `D` of the centre of its own cell `(C i, R i)`,
with `ε, D ≤ 1/8`. Then `L ≥ k - (k - 1)(2 D ε + 3 ε² / 2) - ε² / 2`. -/
theorem one_extra_hole {n k : ℕ} (hk : 8 ≤ k) (hn : k ^ 2 ≤ n + k + 1) {L ε D : ℝ} (hε : 0 ≤ ε)
    (hε8 : ε ≤ 1 / 8) (hD0 : 0 ≤ D) (hD1 : D ≤ 1 / 8) {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ}
    (P : IsPacking n L p θ) (hθ : ∀ i, ∃ z : ℤ, |θ i - z * (Real.pi / 2)| ≤ ε)
    {C R : Fin n → ℕ} (cell : ∀ i, C i < k ∧ R i < k)
    (own : ∀ i j, C i = C j → R i = R j → i = j)
    (close : ∀ i, |(p i).1 - (C i + 1 / 2)| ≤ D ∧ |(p i).2 - (R i + 1 / 2)| ≤ D) :
    k - ((k - 1) * (2 * D * ε + 3 / 2 * ε ^ 2) + ε ^ 2 / 2) ≤ L := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  choose z hz using hθ
  set F := (univ : Finset (Fin n)).image fun i => (C i, R i) with hF
  set H := (range (m + 1) ×ˢ range (m + 1)) \ F with hH
  have hsub : F ⊆ range (m + 1) ×ˢ range (m + 1) := fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    simpa using cell i
  have hFc : F.card = n := by
    rw [hF, card_image_of_injective _ fun i j h => own i j (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2,
      card_univ, Fintype.card_fin]
  have hHc : H.card ≤ m + 1 + 1 := by
    rw [hH, card_sdiff_of_subset hsub, hFc, card_product, card_range, ← sq]; omega
  have hB : Blocked (m + 1) H := all_blocked hk (fun x hx => by
    simpa using (mem_sdiff.1 hx).1) hHc
  have := near_cells hε hε8 hD0 hD1 (turn P fun i => -z i) (untilt hz) cell close hB
    fun c hc r hr h => by
      have h2 : (c, r) ∈ F := by
        by_contra h3
        exact h (mem_sdiff.2 ⟨by simp [hc, hr], h3⟩)
      obtain ⟨i, -, e⟩ := mem_image.1 h2
      exact ⟨i, (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2⟩
  unfold slack at this
  push_cast
  linarith

end Theory
