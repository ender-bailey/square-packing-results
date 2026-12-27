import Mathlib
import Sq26Lean.Defs

/-!
Two open unit squares overlap unless a side direction of one of them separates them.

The proof by Helly's theorem follows `pair_helly` in Michael Li's
`Sq26Lean/Checker/Pair.lean` (github.com/MichaelLLi/packing-26-unit-squares, MIT), with exact
squares in place of polygons with integer sides.
-/

namespace Marks

noncomputable section

def dt (f x : ℝ × ℝ) : ℝ := f.1 * x.1 + f.2 * x.2

theorem dt_isLinear (f : ℝ × ℝ) : IsLinearMap ℝ (dt f) :=
  ⟨fun x y => by simp only [dt, Prod.fst_add, Prod.snd_add]; ring,
   fun c x => by simp only [dt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩

theorem dt_sub (f x y : ℝ × ℝ) : dt f (x - y) = dt f x - dt f y := by
  simp only [dt, Prod.fst_sub, Prod.snd_sub]; ring

/-- Side direction `q` of a square at angle `θ`. -/
def side (q : Fin 4) (θ : ℝ) : ℝ × ℝ :=
  match q with
  | 0 => (Real.cos θ, Real.sin θ)
  | 1 => (-Real.sin θ, Real.cos θ)
  | 2 => (-Real.cos θ, -Real.sin θ)
  | 3 => (Real.sin θ, -Real.cos θ)

/-- Half width of a square at angle `θ` along `f`. -/
def hw (θ : ℝ) (f : ℝ × ℝ) : ℝ := (|dt (side 0 θ) f| + |dt (side 1 θ) f|) / 2

theorem mem_openSquare_iff_sides (c p : ℝ × ℝ) (θ : ℝ) :
    p ∈ Sq26.openSquare c θ ↔ ∀ q, dt (side q θ) (p - c) < 1 / 2 := by
  have h : p ∈ Sq26.openSquare c θ ↔
      |Sq26.ucoord c θ p| < 1 / 2 ∧ |Sq26.vcoord c θ p| < 1 / 2 := Iff.rfl
  rw [h, abs_lt, abs_lt]
  simp only [Sq26.ucoord, Sq26.vcoord]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ q
    fin_cases q <;> simp only [side, dt, Prod.fst_sub, Prod.snd_sub] <;> linarith
  · intro h
    have h1 := h 0; have h2 := h 1; have h3 := h 2; have h4 := h 3
    simp only [side, dt, Prod.fst_sub, Prod.snd_sub] at h1 h2 h3 h4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A point of the open square at the origin that nearly attains the half width along `f`. -/
theorem one_side (θ : ℝ) (f δ : ℝ × ℝ) (h : dt f δ < 1 / 2 + hw θ f) :
    ∃ y : ℝ × ℝ, (∀ q, dt (side q θ) y < 1 / 2) ∧ dt f (δ - y) < 1 / 2 := by
  by_cases hD : dt f δ < 1 / 2
  · refine ⟨0, fun q => by simp [dt], ?_⟩
    rw [sub_zero]; exact hD
  · rw [not_lt] at hD
    have hpos : 0 < hw θ f := by linarith
    obtain ⟨s, hs, hsa⟩ : ∃ s : ℝ, |s| = 1 ∧ s * dt (side 0 θ) f = |dt (side 0 θ) f| := by
      rcases le_total 0 (dt (side 0 θ) f) with h | h
      · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
      · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
    obtain ⟨t, ht, hta⟩ : ∃ t : ℝ, |t| = 1 ∧ t * dt (side 1 θ) f = |dt (side 1 θ) f| := by
      rcases le_total 0 (dt (side 1 θ) f) with h | h
      · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
      · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
    set r := (dt f δ - 1 / 2) / hw θ f with hr
    have hr0 : 0 ≤ r := div_nonneg (by linarith) hpos.le
    have hr1 : r < 1 := (div_lt_one hpos).2 (by linarith)
    have hrh : r * hw θ f = dt f δ - 1 / 2 := div_mul_cancel₀ _ hpos.ne'
    set τ := (r + 1) / 2 with hτ
    have h0 : 0 < τ := by linarith
    have h1 : τ < 1 := by linarith
    have hrτ : r < τ := by linarith
    refine ⟨(τ / 2 * (s * Real.cos θ - t * Real.sin θ), τ / 2 * (s * Real.sin θ + t * Real.cos θ)),
      ?_, ?_⟩
    · have hcs := Real.cos_sq_add_sin_sq θ
      have a1 := abs_le.1 hs.le
      have a2 := abs_le.1 ht.le
      intro q
      fin_cases q <;> simp only [side, dt]
      · have : Real.cos θ * (τ / 2 * (s * Real.cos θ - t * Real.sin θ)) +
            Real.sin θ * (τ / 2 * (s * Real.sin θ + t * Real.cos θ)) = τ / 2 * s := by
          linear_combination (τ / 2 * s) * hcs
        rw [this]; nlinarith
      · have : -Real.sin θ * (τ / 2 * (s * Real.cos θ - t * Real.sin θ)) +
            Real.cos θ * (τ / 2 * (s * Real.sin θ + t * Real.cos θ)) = τ / 2 * t := by
          linear_combination (τ / 2 * t) * hcs
        rw [this]; nlinarith
      · have : -Real.cos θ * (τ / 2 * (s * Real.cos θ - t * Real.sin θ)) +
            -Real.sin θ * (τ / 2 * (s * Real.sin θ + t * Real.cos θ)) = -(τ / 2 * s) := by
          linear_combination (-(τ / 2 * s)) * hcs
        rw [this]; nlinarith
      · have : Real.sin θ * (τ / 2 * (s * Real.cos θ - t * Real.sin θ)) +
            -Real.cos θ * (τ / 2 * (s * Real.sin θ + t * Real.cos θ)) = -(τ / 2 * t) := by
          linear_combination (-(τ / 2 * t)) * hcs
        rw [this]; nlinarith
    · have e : dt f (τ / 2 * (s * Real.cos θ - t * Real.sin θ),
          τ / 2 * (s * Real.sin θ + t * Real.cos θ)) = τ * hw θ f := by
        unfold hw
        rw [← hsa, ← hta]
        simp only [dt, side]
        ring
      rw [dt_sub, e]
      have := mul_lt_mul_of_pos_right hrτ hpos
      linarith

/-- Helly's theorem for two families of half-planes, when every member of one family has a point
in common with the whole of the other. -/
theorem helly_two {n1 n2 : Fin 4 → ℝ × ℝ} (δ : ℝ × ℝ)
    (hA : ∀ j, ∃ y, (∀ i, dt (n1 i) y < 1 / 2) ∧ dt (n2 j) (δ - y) < 1 / 2)
    (hB : ∀ i, ∃ y, (∀ j, dt (n2 j) (δ - y) < 1 / 2) ∧ dt (n1 i) y < 1 / 2) :
    ∃ y, (∀ i, dt (n1 i) y < 1 / 2) ∧ ∀ j, dt (n2 j) (δ - y) < 1 / 2 := by
  classical
  let F : Fin 4 ⊕ Fin 4 → Set (ℝ × ℝ) :=
    Sum.elim (fun i => {y | dt (n1 i) y < 1 / 2}) (fun j => {y | dt (n2 j) (δ - y) < 1 / 2})
  have hconv : ∀ i ∈ (Finset.univ : Finset (Fin 4 ⊕ Fin 4)), Convex ℝ (F i) := by
    rintro (i | j) -
    · exact convex_halfSpace_lt (dt_isLinear _) _
    · have e : F (Sum.inr j) = {y | dt (n2 j) δ - 1 / 2 < dt (n2 j) y} := by
        ext y
        show dt (n2 j) (δ - y) < 1 / 2 ↔ dt (n2 j) δ - 1 / 2 < dt (n2 j) y
        rw [dt_sub]
        constructor <;> intro h <;> linarith
      rw [e]
      exact convex_halfSpace_gt (dt_isLinear _) _
  have hint : ∀ I ⊆ (Finset.univ : Finset (Fin 4 ⊕ Fin 4)),
      I.card ≤ Module.finrank ℝ (ℝ × ℝ) + 1 → (⋂ i ∈ I, F i).Nonempty := by
    intro I _ hcard
    have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [hfr] at hcard
    have hsplit := Finset.card_filter_add_card_filter_not (s := I)
      (fun i : Fin 4 ⊕ Fin 4 => i.isLeft = true)
    have hcases : (I.filter (fun i => i.isLeft = true)).card ≤ 1 ∨
        (I.filter (fun i => ¬ i.isLeft = true)).card ≤ 1 := by omega
    rcases hcases with hL | hR
    · obtain ⟨y, hy1, hy2⟩ : ∃ y, (∀ i, Sum.inl i ∈ I → dt (n1 i) y < 1 / 2) ∧
          ∀ j, dt (n2 j) (δ - y) < 1 / 2 := by
        by_cases hex : ∃ i0, Sum.inl i0 ∈ I
        · obtain ⟨i0, hi0⟩ := hex
          obtain ⟨y, h1, h2⟩ := hB i0
          refine ⟨y, fun i hi => ?_, h1⟩
          have := Finset.card_le_one.mp hL (Sum.inl i) (by simp [hi]) (Sum.inl i0) (by simp [hi0])
          rw [Sum.inl.inj this]; exact h2
        · obtain ⟨y, h1, -⟩ := hB 0
          exact ⟨y, fun i hi => absurd ⟨i, hi⟩ hex, h1⟩
      refine ⟨y, ?_⟩
      simp only [Set.mem_iInter]
      rintro (i | j) hi
      · exact hy1 i hi
      · exact hy2 j
    · obtain ⟨y, hy1, hy2⟩ : ∃ y, (∀ i, dt (n1 i) y < 1 / 2) ∧
          ∀ j, Sum.inr j ∈ I → dt (n2 j) (δ - y) < 1 / 2 := by
        by_cases hex : ∃ j0, Sum.inr j0 ∈ I
        · obtain ⟨j0, hj0⟩ := hex
          obtain ⟨y, h1, h2⟩ := hA j0
          refine ⟨y, h1, fun j hj => ?_⟩
          have := Finset.card_le_one.mp hR (Sum.inr j) (by simp [hj]) (Sum.inr j0) (by simp [hj0])
          rw [Sum.inr.inj this]; exact h2
        · obtain ⟨y, h1, -⟩ := hA 0
          exact ⟨y, h1, fun j hj => absurd ⟨j, hj⟩ hex⟩
      refine ⟨y, ?_⟩
      simp only [Set.mem_iInter]
      rintro (i | j) hj
      · exact hy1 i
      · exact hy2 j hj
  obtain ⟨y, hy⟩ := Convex.helly_theorem' hconv hint
  simp only [Set.mem_iInter] at hy
  exact ⟨y, fun i => hy (Sum.inl i) (Finset.mem_univ _), fun j => hy (Sum.inr j) (Finset.mem_univ _)⟩

/-- If no side direction of either square separates them, the open squares meet. -/
theorem overlap {c1 c2 : ℝ × ℝ} {θ1 θ2 : ℝ}
    (h1 : ∀ q, dt (side q θ1) (c2 - c1) < 1 / 2 + hw θ2 (side q θ1))
    (h2 : ∀ q, dt (side q θ2) (c2 - c1) < 1 / 2 + hw θ1 (side q θ2)) :
    ¬ Disjoint (Sq26.openSquare c1 θ1) (Sq26.openSquare c2 θ2) := by
  have opp : ∀ θ (x : ℝ × ℝ), (∀ q, dt (side q θ) x < 1 / 2) → ∀ q, dt (side q θ) (-x) < 1 / 2 := by
    intro θ x h q
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [side, dt] at h0 h1 h2 h3
    fin_cases q <;> simp only [side, dt, Prod.fst_neg, Prod.snd_neg] <;> linarith
  obtain ⟨y, hy1, hy2⟩ := helly_two (n1 := fun q => side q θ1) (n2 := fun q => side q θ2) (c2 - c1)
    (fun j => one_side θ1 (side j θ2) (c2 - c1) (h2 j))
    (fun i => by
      obtain ⟨y, h3, h4⟩ := one_side θ2 (side i θ1) (c2 - c1) (h1 i)
      exact ⟨c2 - c1 - y, fun j => by rw [sub_sub_cancel]; exact h3 j, h4⟩)
  rw [Set.not_disjoint_iff]
  refine ⟨c1 + y, (mem_openSquare_iff_sides _ _ _).2 (by rw [add_sub_cancel_left]; exact hy1),
    (mem_openSquare_iff_sides _ _ _).2 ?_⟩
  have := opp θ2 _ hy2
  intro q
  have e : c1 + y - c2 = -(c2 - c1 - y) := by abel
  rw [e]; exact this q

end

end Marks
