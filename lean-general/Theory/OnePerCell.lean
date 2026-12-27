import Theory.Bend
import Theory.Rows

/-!
# When the squares must form a grid

If the `k - 1` largest deficits add up to less than `1/√2 + (k - L)`, no two squares can share a
sorted row and a sorted column. So the squares fill the cells of a `k` by `k` grid except one in
each row and column. No tilt has to be small, and no `ε` depends on `k`.
-/

namespace Theory

open Sq26 Finset

/-- Centres of squares that do not overlap are at least 1 apart. -/
theorem one_le_dist {p q : ℝ × ℝ} {α β : ℝ} (h : Disjoint (openSquare p α) (openSquare q β)) :
    1 ≤ (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have key : ∀ (r : ℝ × ℝ) (γ : ℝ), (r.1 - (p.1 + q.1) / 2) ^ 2 + (r.2 - (p.2 + q.2) / 2) ^ 2 < 1 / 4 →
      ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ∈ openSquare r γ := fun r γ hr => by
    have hcs := Real.cos_sq_add_sin_sq γ
    have e : ucoord r γ ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ^ 2 +
        vcoord r γ ((p.1 + q.1) / 2, (p.2 + q.2) / 2) ^ 2 =
        (r.1 - (p.1 + q.1) / 2) ^ 2 + (r.2 - (p.2 + q.2) / 2) ^ 2 := by
      simp only [ucoord, vcoord]
      linear_combination ((r.1 - (p.1 + q.1) / 2) ^ 2 + (r.2 - (p.2 + q.2) / 2) ^ 2) * hcs
    constructor <;> refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    · nlinarith [sq_nonneg (vcoord r γ ((p.1 + q.1) / 2, (p.2 + q.2) / 2))]
    · nlinarith [sq_nonneg (ucoord r γ ((p.1 + q.1) / 2, (p.2 + q.2) / 2))]
  exact Set.disjoint_left.1 h (key p α (by linarith)) (key q β (by linarith))

/-- Groups of `m` in a list of `m (m + 1)`. -/
theorem group_card {m q : ℕ} (hq : q < m + 1) (σ : Equiv.Perm (Fin (m * (m + 1)))) :
    (univ.filter fun i => (σ.symm i : ℕ) / m = q).card = m := by
  have hb : ∀ a < m, m * q + a < m * (m + 1) := fun a ha => by
    have : m * (q + 1) ≤ m * (m + 1) := Nat.mul_le_mul_left m hq
    rw [Nat.mul_succ] at this
    omega
  have : (univ : Finset (Fin m)).card = (univ.filter fun i => (σ.symm i : ℕ) / m = q).card := by
    refine card_bij (fun a _ => σ ⟨m * q + a, hb a a.2⟩) (fun a _ => ?_) (fun a _ b _ hab => ?_)
      (fun i hi => ?_)
    · rw [mem_filter, Equiv.symm_apply_apply]
      refine ⟨mem_univ _, ?_⟩
      dsimp only
      rw [Nat.mul_add_div (by have := a.2; omega), Nat.div_eq_of_lt a.2, add_zero]
    · have := Fin.mk.inj_iff.1 (σ.injective hab)
      exact Fin.ext (by omega)
    · have hi := (mem_filter.1 hi).2
      have hm : 0 < m := Nat.pos_of_ne_zero fun h => by
        have := i.2; simp [h] at this
      refine ⟨⟨(σ.symm i : ℕ) % m, Nat.mod_lt _ hm⟩, mem_univ _, ?_⟩
      rw [← Equiv.eq_symm_apply]
      refine Fin.ext ?_
      dsimp only
      rw [← hi]; exact Nat.div_add_mod _ _
  rw [← this, card_univ, Fintype.card_fin]

/-- Two centres in one sorted group of heights are at most `D - (m + 1 - L)` apart in height. -/
theorem group_width {m : ℕ} {L D : ℝ} {p : Fin (m * (m + 1)) → ℝ × ℝ} {θ : Fin (m * (m + 1)) → ℝ}
    (P : IsPacking (m * (m + 1)) L p θ) (hL : L < m + 1)
    (hD : ∀ C : Finset (Fin (m * (m + 1))), C.card = m → ∑ x ∈ C, (1 - reach (θ x)) ≤ D)
    (σ : Equiv.Perm (Fin (m * (m + 1)))) (hσ : Monotone fun i => (p (σ i)).2)
    {i j : Fin (m * (m + 1))} (h : (σ.symm i : ℕ) / m = (σ.symm j : ℕ) / m) :
    (p j).2 - (p i).2 ≤ D - (m + 1 - L) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by have := i.2; simp [h] at this
  have P' : IsPacking (m * (m + 1)) L (p ∘ σ) (θ ∘ σ) :=
    ⟨fun _ => P.inside _, fun _ _ h => P.disjoint _ _ (σ.injective.ne h)⟩
  have hD' : ∀ C : Finset (Fin (m * (m + 1))), C.card = m →
      ∑ x ∈ C, (1 - reach ((θ ∘ σ) x)) ≤ D := fun C hC => by
    have := hD (C.map σ.toEmbedding) (by rw [card_map, hC])
    rwa [sum_map] at this
  have := bend (r := (σ.symm i : ℕ) / m) (i := σ.symm i) (j := σ.symm j) P' hL hσ hD'
    (Nat.mul_div_le _ _) (by rw [h]; have := Nat.div_add_mod (σ.symm j : ℕ) m
                             have := Nat.mod_lt (σ.symm j : ℕ) hm; omega)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this

/-- **The grid is forced.** Let `m (m + 1)` squares fit in side `L < m + 1`, and let any `m`
deficits add up to at most `D` with `D - (m + 1 - L) < 1/√2`. Sort them into rows by height (`σ`)
and into columns from left to right (`τ`). Then every cell holds at most one square, each row and
each column misses exactly one cell, and the other cells are all filled. -/
theorem one_per_cell {m : ℕ} {L D : ℝ} {p : Fin (m * (m + 1)) → ℝ × ℝ}
    {θ : Fin (m * (m + 1)) → ℝ} (P : IsPacking (m * (m + 1)) L p θ) (hL : L < m + 1)
    (hD : ∀ C : Finset (Fin (m * (m + 1))), C.card = m → ∑ x ∈ C, (1 - reach (θ x)) ≤ D)
    (hw : 2 * (D - (m + 1 - L)) ^ 2 < 1)
    (σ τ : Equiv.Perm (Fin (m * (m + 1)))) (hσ : Monotone fun i => (p (σ i)).2)
    (hτ : Monotone fun i => (p (τ i)).1) :
    (∀ i j, (τ.symm i : ℕ) / m = (τ.symm j : ℕ) / m → (σ.symm i : ℕ) / m = (σ.symm j : ℕ) / m →
      i = j) ∧
    ∃ h v : ℕ → ℕ, Holes (m + 1) h v ∧
      (∀ i, (τ.symm i : ℕ) / m ≠ v ((σ.symm i : ℕ) / m)) ∧
      ∀ c < m + 1, ∀ r < m + 1, c ≠ v r →
        ∃ i, (τ.symm i : ℕ) / m = c ∧ (σ.symm i : ℕ) / m = r := by
  have hinj : ∀ i j, (τ.symm i : ℕ) / m = (τ.symm j : ℕ) / m →
      (σ.symm i : ℕ) / m = (σ.symm j : ℕ) / m → i = j := fun i j hc hr => by
    by_contra hij
    have y1 := group_width P hL hD σ hσ hr
    have y2 := group_width P hL hD σ hσ hr.symm
    have D2 : ∀ C : Finset (Fin (m * (m + 1))), C.card = m →
        ∑ x ∈ C, (1 - reach (-θ x)) ≤ D := fun C hC => by
      simpa only [reach_neg] using hD C hC
    have x1 := group_width (swap P) hL D2 τ hτ hc
    have x2 := group_width (swap P) hL D2 τ hτ hc.symm
    dsimp only at x1 x2
    have := one_le_dist (P.disjoint i j hij)
    nlinarith [sq_le_sq' (by linarith) x1, sq_le_sq' (by linarith) y1]
  have hlt : ∀ (ρ : Equiv.Perm (Fin (m * (m + 1)))) i, (ρ.symm i : ℕ) / m < m + 1 := fun ρ i =>
    Nat.div_lt_of_lt_mul (ρ.symm i).2
  exact ⟨hinj, cells (hlt τ) (hlt σ) hinj (fun q hq => group_card hq τ) fun q hq => group_card hq σ⟩

end Theory
