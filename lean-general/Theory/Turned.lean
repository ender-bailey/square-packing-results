import Theory.Loosen
import Theory.Upright
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Result 5, the packing: a loosening pattern beats the grid

`loosened`: if `H` is a loosening pattern of holes in the `k` by `k` grid, the other cells hold
squares, all turned by the same small angle `θ`, in side `k - θ + (k + 3) θ²`, which is below `k`.
-/

namespace Theory

open Finset Sq26

/-- A crossing from row `s` of the first column has reached column `c` in row `r`. -/
inductive Reach (k : ℕ) (H : Finset (ℕ × ℕ)) (s : ℕ) : ℕ → ℕ → Prop
  | start : s < k → (0, s) ∉ H → Reach k H s 0 s
  | step {c r r' : ℕ} : Reach k H s c r → c + 1 < k → r' < k → (c + 1, r') ∉ H →
      (r' = r ∨ r' = r + 1) → Reach k H s (c + 1) r'

theorem Reach.path {k s c r : ℕ} {H : Finset (ℕ × ℕ)} (h : Reach k H s c r) :
    ∃ y : ℕ → ℕ, y 0 = s ∧ y c = r ∧ (∀ i ≤ c, y i < k ∧ (i, y i) ∉ H) ∧
      ∀ i < c, y (i + 1) = y i ∨ y (i + 1) = y i + 1 := by
  induction h with
  | start h1 h2 =>
    refine ⟨fun _ => s, rfl, rfl, fun i hi => ?_, fun i hi => by omega⟩
    obtain rfl : i = 0 := by omega
    exact ⟨h1, h2⟩
  | @step c r r' _ h1 h2 h3 h4 ih =>
    obtain ⟨y, y0, yc, ya, yb⟩ := ih
    refine ⟨fun i => if i ≤ c then y i else r', by simpa using y0, by simp, fun i hi => ?_,
      fun i hi => ?_⟩
    · beta_reduce
      split
      · exact ya i (by assumption)
      · obtain rfl : i = c + 1 := by omega
        exact ⟨h2, h3⟩
    · rcases Nat.lt_or_ge i c with hc | hc
      · simpa [show i + 1 ≤ c by omega, show i ≤ c by omega] using yb i hc
      · obtain rfl : i = c := by omega
        simpa [yc] using h4

/-- How far each square may move sideways, from the crossings that reach it. -/
theorem potential {k : ℕ} {H : Finset (ℕ × ℕ)}
    (h : ∀ y, Across k H y → y 0 + 2 ≤ y (k - 1)) :
    ∃ U : ℕ → ℕ → ℕ, (∀ c r, U c r ≤ k + 1) ∧ (∀ r < k, (0, r) ∉ H → r + 2 ≤ U 0 r) ∧
      (∀ r < k, (k - 1, r) ∉ H → U (k - 1) r ≤ r) ∧
      ∀ c r r', c + 1 < k → r' < k → (c + 1, r') ∉ H → (r' = r ∨ r' = r + 1) →
        U c r ≤ U (c + 1) r' := by
  classical
  refine ⟨fun c r => ((range k).filter fun s => Reach k H s c r).sup fun s => s + 2,
    fun c r => Finset.sup_le fun s hs => ?_, fun r hr hH => ?_, fun r hr _ =>
      Finset.sup_le fun s hs => ?_, fun c r r' hc hr' hH hs => Finset.sup_mono fun s hs' => ?_⟩
  · have := mem_range.1 (mem_filter.1 hs).1
    omega
  · exact le_sup (f := fun s => s + 2) (mem_filter.2 ⟨mem_range.2 hr, Reach.start hr hH⟩)
  · obtain ⟨y, y0, yc, ya, yb⟩ := (mem_filter.1 hs).2.path
    have := h y ⟨fun c hc => ya c (by omega), fun c hc => yb c (by omega)⟩
    omega
  · have := mem_filter.1 hs'
    exact mem_filter.2 ⟨this.1, this.2.step hc hr' hH hs⟩

theorem mem_turn {k : ℕ} {H : Finset (ℕ × ℕ)} (hin : ∀ x ∈ H, x.1 < k ∧ x.2 < k) {c r : ℕ}
    (hc : c < k) : (r, k - 1 - c) ∈ H.image (turnCell k) ↔ (c, r) ∈ H := by
  simp only [mem_image, turnCell, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, h1, h2, h3⟩
    have := (hin _ h1).1
    dsimp only at this h2 h3
    obtain rfl : a = c := by omega
    exact h2 ▸ h1
  · exact fun h => ⟨_, h, rfl, rfl⟩

/-- Two squares at one angle, a full side apart along one of their axes. -/
theorem parallel_disjoint {θ : ℝ} {p q : ℝ × ℝ}
    (h : 1 ≤ |ucoord p θ q| ∨ 1 ≤ |vcoord p θ q|) : Disjoint (openSquare p θ) (openSquare q θ) := by
  rw [Set.disjoint_left]
  rintro z ⟨a1, a2⟩ ⟨b1, b2⟩
  have e1 : ucoord p θ q = ucoord p θ z - ucoord q θ z := by simp only [ucoord]; ring
  have e2 : vcoord p θ q = vcoord p θ z - vcoord q θ z := by simp only [vcoord]; ring
  rw [abs_lt] at a1 a2 b1 b2
  rcases h with h | h
  · rw [e1, le_abs] at h
    rcases h with h | h <;> linarith [a1.1, a1.2, b1.1, b1.2]
  · rw [e2, le_abs] at h
    rcases h with h | h <;> linarith [a2.1, a2.2, b2.1, b2.2]

/-- A square lies in the board if its centre is far enough from the walls. -/
theorem in_board {L θ : ℝ} {p : ℝ × ℝ} (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ)
    (h1 : (Real.cos θ + Real.sin θ) / 2 ≤ p.1) (h2 : p.1 + (Real.cos θ + Real.sin θ) / 2 ≤ L)
    (h3 : (Real.cos θ + Real.sin θ) / 2 ≤ p.2) (h4 : p.2 + (Real.cos θ + Real.sin θ) / 2 ≤ L) :
    unitSquare p θ ⊆ board L := by
  rintro z ⟨a, b⟩
  have hcs := Real.cos_sq_add_sin_sq θ
  have e1 : z.1 = p.1 + ucoord p θ z * Real.cos θ - vcoord p θ z * Real.sin θ := by
    simp only [ucoord, vcoord]; linear_combination (-(z.1 - p.1)) * hcs
  have e2 : z.2 = p.2 + ucoord p θ z * Real.sin θ + vcoord p θ z * Real.cos θ := by
    simp only [ucoord, vcoord]; linear_combination (-(z.2 - p.2)) * hcs
  obtain ⟨a1, a2⟩ := abs_le.1 a
  obtain ⟨b1, b2⟩ := abs_le.1 b
  have m1 := mul_le_mul_of_nonneg_right a1 hc
  have m2 := mul_le_mul_of_nonneg_right a2 hc
  have m3 := mul_le_mul_of_nonneg_right a1 hs
  have m4 := mul_le_mul_of_nonneg_right a2 hs
  have m5 := mul_le_mul_of_nonneg_right b1 hc
  have m6 := mul_le_mul_of_nonneg_right b2 hc
  have m7 := mul_le_mul_of_nonneg_right b1 hs
  have m8 := mul_le_mul_of_nonneg_right b2 hs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The four walls, for the square of cell `(i, j)` moved by `θ u, θ v` along its own axes. -/
theorem walls {K θ c s i j u v : ℝ} (hK : 1 ≤ K) (h0 : 0 ≤ θ) (h1 : 4 * (K + 1) * θ ≤ 1)
    (hc : c ≤ 1) (hc' : 1 - θ ^ 2 / 2 ≤ c) (hs : s ≤ θ) (hs' : θ - θ ^ 3 / 4 ≤ s)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hiK : i + 1 ≤ K) (hjK : j + 1 ≤ K)
    (hu : -1 ≤ u) (huK : u ≤ K) (hv : v ≤ 0) (hvK : -(K + 1) ≤ v)
    (left : i = 0 ∧ j + 1 ≤ u ∨ 1 ≤ i) (right : u ≤ j - 1 ∨ i + 2 ≤ K)
    (low : j = 0 ∧ -i ≤ v ∨ 1 ≤ j) (high : v ≤ -i - 2 ∨ j + 2 ≤ K) :
    (c + s) / 2 ≤ (i + 1 / 2 + θ * u) * c - (j + 1 / 2 + θ * v) * s + θ ^ 2 ∧
    (i + 1 / 2 + θ * u) * c - (j + 1 / 2 + θ * v) * s + θ ^ 2 + (c + s) / 2 ≤
      K - θ + (K + 3) * θ ^ 2 ∧
    (c + s) / 2 ≤ (i + 1 / 2 + θ * u) * s + (j + 1 / 2 + θ * v) * c + 2 * θ ^ 2 ∧
    (i + 1 / 2 + θ * u) * s + (j + 1 / 2 + θ * v) * c + 2 * θ ^ 2 + (c + s) / 2 ≤
      K - θ + (K + 3) * θ ^ 2 := by
  have hθ : θ ≤ 1 / 8 := by linarith [mul_nonneg h0 (by linarith : 0 ≤ K - 1)]
  have t2 : 0 ≤ θ ^ 2 := sq_nonneg _
  have t2' : θ ^ 2 ≤ θ / 8 := by linarith [mul_nonneg h0 (by linarith : 0 ≤ 1 / 8 - θ)]
  have t3' : 0 ≤ θ ^ 3 := by positivity
  have Kθ : (K + 1) * θ ≤ 1 / 4 := by linarith
  have Kθ2 : (K + 1) * θ ^ 2 ≤ θ / 4 := by linarith [mul_nonneg h0 (by linarith : 0 ≤ 1 / 4 - (K + 1) * θ)]
  have t3 : (K + 1) * θ ^ 3 ≤ θ ^ 2 / 4 := by linarith [mul_nonneg t2 (by linarith : 0 ≤ 1 / 4 - (K + 1) * θ)]
  have t4 : θ ^ 3 ≤ θ ^ 2 / 8 := by linarith [mul_nonneg t2 (by linarith : 0 ≤ 1 / 8 - θ)]
  have hs0 : 0 ≤ s := by linarith [mul_nonneg h0 (by linarith : 0 ≤ 1 - θ ^ 2)]
  have hc0 : 0 ≤ c := by linarith
  -- each product, with its error
  have a1 : θ * u - (K + 1) * θ ^ 3 / 2 ≤ θ * u * c := by
    linarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ u + 1)) (by linarith : 0 ≤ c - (1 - θ ^ 2 / 2)), mul_nonneg h0 (by linarith : 0 ≤ 1 - c), mul_nonneg t3' (by linarith : 0 ≤ K - u)]
  have a2 : θ * u * c ≤ θ * u + θ ^ 3 / 2 := by
    linarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ u + 1)) (by linarith : 0 ≤ 1 - c), mul_nonneg h0 (by linarith : 0 ≤ c - (1 - θ ^ 2 / 2))]
  have b1 : θ * v ≤ θ * v * c := by
    linarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ -v)) (by linarith : 0 ≤ 1 - c)]
  have b2 : θ * v * c ≤ θ * v + (K + 1) * θ ^ 3 / 2 := by
    linarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ -v)) (by linarith : 0 ≤ c - (1 - θ ^ 2 / 2)), mul_nonneg t3' (by linarith : 0 ≤ v + (K + 1))]
  have c1 : -θ ^ 2 ≤ θ * u * s := by
    linarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ u + 1)) hs0, mul_nonneg h0 (by linarith : 0 ≤ θ - s)]
  have c2 : θ * u * s ≤ K * θ ^ 2 := by
    linarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ K - u)) hs0, mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ K)) (by linarith : 0 ≤ θ - s)]
  have d1 : θ * v * s ≤ 0 := by
    linarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ -v)) hs0]
  have d2 : -((K + 1) * θ ^ 2) ≤ θ * v * s := by
    linarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ v + (K + 1))) hs0, mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ K + 1)) (by linarith : 0 ≤ θ - s)]
  have e1 : j * s ≤ j * θ := mul_le_mul_of_nonneg_left hs hj
  have e2 : j * θ - (K + 1) * θ ^ 3 / 4 ≤ j * s := by
    linarith [mul_nonneg hj (by linarith : 0 ≤ s - (θ - θ ^ 3 / 4)), mul_nonneg t3' (by linarith : 0 ≤ K + 1 - j)]
  have f1 : i * s ≤ i * θ := mul_le_mul_of_nonneg_left hs hi
  have f2 : i * θ - (K + 1) * θ ^ 3 / 4 ≤ i * s := by
    linarith [mul_nonneg hi (by linarith : 0 ≤ s - (θ - θ ^ 3 / 4)), mul_nonneg t3' (by linarith : 0 ≤ K + 1 - i)]
  have g1 : i * c ≤ i := by linarith [mul_nonneg hi (by linarith : 0 ≤ 1 - c)]
  have g2 : j * c ≤ j := by linarith [mul_nonneg hj (by linarith : 0 ≤ 1 - c)]
  have jθ : 0 ≤ j * θ := mul_nonneg hj h0
  have iθ : 0 ≤ i * θ := mul_nonneg hi h0
  have k1 : j * θ + θ ≤ 1 / 4 := by linarith [mul_nonneg h0 (by linarith : 0 ≤ K - j)]
  have k2 : i * θ + θ ≤ 1 / 4 := by linarith [mul_nonneg h0 (by linarith : 0 ≤ K - i)]
  have u1 : -θ ≤ θ * u := by linarith [mul_nonneg h0 (by linarith : 0 ≤ u + 1)]
  have u2 : θ * u ≤ 1 / 4 - θ := by linarith [mul_nonneg h0 (by linarith : 0 ≤ K - u)]
  have v1 : -(1 / 4) ≤ θ * v := by linarith [mul_nonneg h0 (by linarith : 0 ≤ v + (K + 1))]
  have v2 : θ * v ≤ 0 := by linarith [mul_nonneg h0 (by linarith : 0 ≤ -v)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases left with ⟨rfl, h⟩ | h
    · have := mul_le_mul_of_nonneg_left h h0
      linarith
    · have := mul_le_mul_of_nonneg_right h hc0
      linarith
  · rcases right with h | h
    · have := mul_le_mul_of_nonneg_left h h0
      linarith
    · linarith
  · rcases low with ⟨rfl, h⟩ | h
    · have := mul_le_mul_of_nonneg_left h h0
      linarith
    · have := mul_le_mul_of_nonneg_right h hc0
      linarith
  · rcases high with h | h
    · have := mul_le_mul_of_nonneg_left h h0
      linarith
    · linarith

/-- **Result 5, existence.** A loosening pattern of holes lets the other squares, all turned by a
small angle `θ`, fit in side `k - θ + (k + 3) θ²`. -/
theorem loosened_at {k : ℕ} (hk : 1 ≤ k) {H : Finset (ℕ × ℕ)} (P : Loosening k H) {θ : ℝ}
    (h0 : 0 < θ) (h1 : 4 * ((k : ℝ) + 1) * θ ≤ 1) :
    ∃ p, IsPacking (k ^ 2 - H.card) (k - θ + (k + 3) * θ ^ 2) p fun _ => θ := by
  classical
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : θ ≤ 1 / 8 := by nlinarith
  obtain ⟨U, U1, U2, U3, U4⟩ := potential P.across
  have hturn : ∀ y, Across k (H.image (turnCell k)) y → y 0 + 2 ≤ y (k - 1) := fun y hy => by
    have := P.upwards (fun r => k - 1 - y r) ⟨fun r hr => ?_, fun r hr => ?_⟩
    · have a1 := (hy.1 0 (by omega)).1
      have a2 := (hy.1 (k - 1) (by omega)).1
      omega
    · obtain ⟨a1, a2⟩ := hy.1 r hr
      beta_reduce
      refine ⟨by omega, fun h => a2 ?_⟩
      have := (mem_turn P.inside (by omega)).2 h
      rwa [show k - 1 - (k - 1 - y r) = y r by omega] at this
    · have a1 := (hy.1 r (by omega)).1
      have a2 := (hy.1 (r + 1) (by omega)).1
      have := hy.2 r hr
      beta_reduce
      omega
  obtain ⟨V, V1, V2, V3, V4⟩ := potential hturn
  let cells := (range k ×ˢ range k) \ H
  have hcard : cells.card = k ^ 2 - H.card := by
    rw [card_sdiff_of_subset (fun x hx => by
      have := P.inside x hx
      simpa using this), card_product, card_range, sq]
  let X : ℕ × ℕ → ℝ := fun x => x.1 + 1 / 2 + θ * ((U x.1 x.2 : ℝ) - 1)
  let Y : ℕ × ℕ → ℝ := fun x => x.2 + 1 / 2 + θ * ((V x.2 (k - 1 - x.1) : ℝ) - (k + 1))
  let cen : ℕ × ℕ → ℝ × ℝ := fun x =>
    (X x * Real.cos θ - Y x * Real.sin θ + θ ^ 2, X x * Real.sin θ + Y x * Real.cos θ + 2 * θ ^ 2)
  have hcs := Real.cos_sq_add_sin_sq θ
  have eu : ∀ x y, ucoord (cen x) θ (cen y) = X y - X x := fun x y => by
    simp only [ucoord, cen]; linear_combination (X y - X x) * hcs
  have ev : ∀ x y, vcoord (cen x) θ (cen y) = Y y - Y x := fun x y => by
    simp only [vcoord, cen]; linear_combination (Y y - Y x) * hcs
  have hmem : ∀ x ∈ cells, x.1 < k ∧ x.2 < k ∧ (x.1, x.2) ∉ H := fun x hx => by
    simp only [cells, mem_sdiff, mem_product, mem_range] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  -- sizes of the displacements
  have hU : ∀ c r, 0 ≤ θ * (U c r : ℝ) ∧ θ * (U c r : ℝ) ≤ 1 / 4 := fun c r => by
    have : (U c r : ℝ) ≤ k + 1 := by exact_mod_cast U1 c r
    exact ⟨by positivity, by nlinarith⟩
  have hV : ∀ c r, 0 ≤ θ * (V c r : ℝ) ∧ θ * (V c r : ℝ) ≤ 1 / 4 := fun c r => by
    have : (V c r : ℝ) ≤ k + 1 := by exact_mod_cast V1 c r
    exact ⟨by positivity, by nlinarith⟩
  have farX : ∀ x y : ℕ × ℕ, x.1 + 2 ≤ y.1 → 1 ≤ X y - X x := fun x y h => by
    have h' : (x.1 : ℝ) + 2 ≤ y.1 := by exact_mod_cast h
    have := hU x.1 x.2
    have := hU y.1 y.2
    simp only [X]; linarith
  have farY : ∀ x y : ℕ × ℕ, x.2 + 2 ≤ y.2 → 1 ≤ Y y - Y x := fun x y h => by
    have h' : (x.2 : ℝ) + 2 ≤ y.2 := by exact_mod_cast h
    have := hV x.2 (k - 1 - x.1)
    have := hV y.2 (k - 1 - y.1)
    simp only [Y]; linarith
  have nearX : ∀ x ∈ cells, ∀ y ∈ cells, y.1 = x.1 + 1 → (y.2 = x.2 ∨ y.2 = x.2 + 1) →
      1 ≤ X y - X x := fun x _ y hy h h' => by
    obtain ⟨y1, y2, y3⟩ := hmem y hy
    rw [h] at y1 y3
    have a : (U x.1 x.2 : ℝ) ≤ U y.1 y.2 := by
      rw [h]; exact_mod_cast U4 x.1 x.2 y.2 y1 y2 y3 h'
    have := mul_le_mul_of_nonneg_left a h0.le
    have h2 : (y.1 : ℝ) = x.1 + 1 := by exact_mod_cast h
    simp only [X]; linarith
  have nearY : ∀ x ∈ cells, ∀ y ∈ cells, y.2 = x.2 + 1 → (y.1 = x.1 ∨ y.1 + 1 = x.1) →
      1 ≤ Y y - Y x := fun x hx y hy h h' => by
    obtain ⟨x1, -, -⟩ := hmem x hx
    obtain ⟨y1, y2, y3⟩ := hmem y hy
    have y4 := fun hh => y3 ((mem_turn P.inside y1).1 hh)
    rw [h] at y2 y4
    have a : (V x.2 (k - 1 - x.1) : ℝ) ≤ V y.2 (k - 1 - y.1) := by
      rw [h]; exact_mod_cast V4 x.2 (k - 1 - x.1) (k - 1 - y.1) y2 (by omega) y4 (by omega)
    have := mul_le_mul_of_nonneg_left a h0.le
    have h2 : (y.2 : ℝ) = x.2 + 1 := by exact_mod_cast h
    simp only [Y]; linarith
  let e : Fin (k ^ 2 - H.card) ≃ cells := (finCongr hcard.symm).trans cells.equivFin.symm
  refine ⟨fun i => cen (e i).1, fun i => ?_, fun i j hij => ?_⟩
  · -- inside the container
    obtain ⟨⟨a, b⟩, hx⟩ := e i
    obtain ⟨x1, x2, x3⟩ := hmem _ hx
    dsimp only at x1 x2 x3
    have c1 : (a : ℝ) + 1 ≤ k := by exact_mod_cast x1
    have c2 : (b : ℝ) + 1 ≤ k := by exact_mod_cast x2
    have x4 : (b, k - 1 - a) ∉ H.image (turnCell k) := fun h => x3 ((mem_turn P.inside x1).1 h)
    have u1 : (U a b : ℝ) ≤ k + 1 := by exact_mod_cast U1 a b
    have v1 : (V b (k - 1 - a) : ℝ) ≤ k + 1 := by exact_mod_cast V1 b (k - 1 - a)
    have cs : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
    have sn : θ - θ ^ 3 / 4 ≤ Real.sin θ := by
      linarith [Real.sin_gt_sub_cube h0, pow_pos h0 3]
    have hsub : ((k - 1 - a : ℕ) : ℝ) = k - 1 - a := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hk, Nat.cast_one]
    obtain ⟨w1, w2, w3, w4⟩ := walls (K := k) (i := a) (j := b) (u := (U a b : ℝ) - 1)
      (v := (V b (k - 1 - a) : ℝ) - (k + 1)) hK h0.le h1 (Real.cos_le_one θ) cs
      (Real.sin_lt h0).le sn (Nat.cast_nonneg a) (Nat.cast_nonneg b) c1 c2
      (by linarith [(Nat.cast_nonneg (U a b) : (0 : ℝ) ≤ _)]) (by linarith) (by linarith)
      (by linarith [(Nat.cast_nonneg (V b (k - 1 - a)) : (0 : ℝ) ≤ _)])
      (by
        rcases Nat.eq_zero_or_pos a with rfl | h
        · have h2 : ((b : ℝ) + 2) ≤ U 0 b := by exact_mod_cast U2 b x2 x3
          exact Or.inl ⟨Nat.cast_zero, by linarith⟩
        · exact Or.inr (by exact_mod_cast h))
      (by
        rcases Nat.lt_or_ge (a + 1) k with h | h
        · exact Or.inr (by exact_mod_cast h)
        · obtain rfl : a = k - 1 := by omega
          have h2 : (U (k - 1) b : ℝ) ≤ b := by exact_mod_cast U3 b x2 x3
          exact Or.inl (by linarith))
      (by
        rcases Nat.eq_zero_or_pos b with rfl | h
        · have h2 : (((k - 1 - a : ℕ) : ℝ) + 2) ≤ V 0 (k - 1 - a) := by
            exact_mod_cast V2 (k - 1 - a) (by omega) x4
          rw [hsub] at h2
          exact Or.inl ⟨Nat.cast_zero, by linarith⟩
        · exact Or.inr (by exact_mod_cast h))
      (by
        rcases Nat.lt_or_ge (b + 1) k with h | h
        · exact Or.inr (by exact_mod_cast h)
        · obtain rfl : b = k - 1 := by omega
          have h2 : (V (k - 1) (k - 1 - a) : ℝ) ≤ ((k - 1 - a : ℕ) : ℝ) := by
            exact_mod_cast V3 (k - 1 - a) (by omega) x4
          rw [hsub] at h2
          exact Or.inl (by linarith))
    have hsin : 0 ≤ Real.sin θ := by nlinarith [mul_nonneg h0.le (sq_nonneg θ)]
    exact in_board (by nlinarith) hsin w1 w2 w3 w4
  · -- no overlap
    have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    apply parallel_disjoint
    rw [eu, ev]
    have hx := (e i).2
    have hy := (e j).2
    generalize (e i).1 = x at *
    generalize (e j).1 = y at *
    have hne' : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    have key : 1 ≤ X y - X x ∨ 1 ≤ X x - X y ∨ 1 ≤ Y y - Y x ∨ 1 ≤ Y x - Y y := by
      by_cases a1 : x.1 + 2 ≤ y.1
      · exact Or.inl (farX x y a1)
      by_cases a2 : y.1 + 2 ≤ x.1
      · exact Or.inr (Or.inl (farX y x a2))
      by_cases a3 : x.2 + 2 ≤ y.2
      · exact Or.inr (Or.inr (Or.inl (farY x y a3)))
      by_cases a4 : y.2 + 2 ≤ x.2
      · exact Or.inr (Or.inr (Or.inr (farY y x a4)))
      by_cases b1 : y.1 = x.1 + 1 ∧ (y.2 = x.2 ∨ y.2 = x.2 + 1)
      · exact Or.inl (nearX x hx y hy b1.1 b1.2)
      by_cases b2 : x.1 = y.1 + 1 ∧ (x.2 = y.2 ∨ x.2 = y.2 + 1)
      · exact Or.inr (Or.inl (nearX y hy x hx b2.1 b2.2))
      by_cases b3 : y.2 = x.2 + 1 ∧ (y.1 = x.1 ∨ y.1 + 1 = x.1)
      · exact Or.inr (Or.inr (Or.inl (nearY x hx y hy b3.1 b3.2)))
      exact Or.inr (Or.inr (Or.inr (nearY y hy x hx (by omega) (by omega))))
    rcases key with h | h | h | h
    · exact Or.inl (h.trans (le_abs_self _))
    · exact Or.inl (h.trans (by rw [← neg_sub]; exact neg_le_abs _))
    · exact Or.inr (h.trans (le_abs_self _))
    · exact Or.inr (h.trans (by rw [← neg_sub]; exact neg_le_abs _))

/-- `loosened_at` without the tilt. -/
theorem loosened {k : ℕ} (hk : 1 ≤ k) {H : Finset (ℕ × ℕ)} (P : Loosening k H) {θ : ℝ}
    (h0 : 0 < θ) (h1 : 4 * ((k : ℝ) + 1) * θ ≤ 1) :
    Packs (k ^ 2 - H.card) (k - θ + (k + 3) * θ ^ 2) :=
  let ⟨p, h⟩ := loosened_at hk P h0 h1
  ⟨p, _, h⟩

end Theory
