import Marks.Overlap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Nearly upright squares

What a square of small tilt does to a wall, to a horizontal or vertical line, and to a
neighbour. Every statement is an exact inequality with an explicit error.
-/

namespace Theory

open Sq26

/-- A square inside the board stays half its width away from each wall. -/
theorem wall {L θ : ℝ} {p : ℝ × ℝ} (h : unitSquare p θ ⊆ board L) :
    (Real.cos θ + |Real.sin θ|) / 2 ≤ p.1 ∧ p.1 ≤ L - (Real.cos θ + |Real.sin θ|) / 2 ∧
    (Real.cos θ + |Real.sin θ|) / 2 ≤ p.2 ∧ p.2 ≤ L - (Real.cos θ + |Real.sin θ|) / 2 := by
  have hcs := Real.cos_sq_add_sin_sq θ
  have corner : ∀ a b : ℝ, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 →
      (p.1 + a * Real.cos θ - b * Real.sin θ, p.2 + a * Real.sin θ + b * Real.cos θ) ∈ board L := by
    intro a b ha hb
    apply h
    constructor
    · have e : ucoord p θ (p.1 + a * Real.cos θ - b * Real.sin θ,
          p.2 + a * Real.sin θ + b * Real.cos θ) = a := by
        simp only [ucoord]; linear_combination a * hcs
      rw [e]; exact ha
    · have e : vcoord p θ (p.1 + a * Real.cos θ - b * Real.sin θ,
          p.2 + a * Real.sin θ + b * Real.cos θ) = b := by
        simp only [vcoord]; linear_combination b * hcs
      rw [e]; exact hb
  have p1 : |(1 / 2 : ℝ)| ≤ 1 / 2 := by rw [abs_of_pos]; norm_num
  have p2 : |(-(1 / 2) : ℝ)| ≤ 1 / 2 := by rw [abs_neg]; exact p1
  obtain ⟨a1, a2, a3, a4⟩ := corner _ _ p1 p1
  obtain ⟨b1, b2, b3, b4⟩ := corner _ _ p1 p2
  obtain ⟨c1, c2, c3, c4⟩ := corner _ _ p2 p1
  obtain ⟨d1, d2, d3, d4⟩ := corner _ _ p2 p2
  dsimp only at *
  rcases abs_cases (Real.sin θ) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The two own coordinates along a chord, with `z` the offset of the line and `u` the position
on the chord. -/
theorem chord_abs {c s z u : ℝ} (hc : 0 < c) (h1 : c ^ 2 + s ^ 2 = 1) (hz : 2 * |z| < c * (1 - |s|))
    (hu : |u| ≤ 1 / 2) :
    |(-(z * s) / c + u) * c + z * s| = |u| * c ∧ |-(-(z * s) / c + u) * s + z * c| < 1 / 2 := by
  constructor
  · have : (-(z * s) / c + u) * c + z * s = u * c := by field_simp; ring
    rw [this, abs_mul, abs_of_pos hc]
  · have : -(-(z * s) / c + u) * s + z * c = z / c + -(u * s) := by
      field_simp
      linear_combination z * h1
    rw [this]
    have a1 : |z / c| < (1 - |s|) / 2 := by
      rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc]; linarith
    have a2 : |-(u * s)| ≤ 1 / 2 * |s| := by
      rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    linarith [abs_add_le (z / c) (-(u * s))]

/-- The middle of the chord that a horizontal line at height `v` cuts from a square. -/
noncomputable def midX (p : ℝ × ℝ) (θ v : ℝ) : ℝ := p.1 + -((v - p.2) * Real.sin θ) / Real.cos θ
/-- The middle of the chord that a vertical line at `v` cuts from a square. -/
noncomputable def midY (p : ℝ × ℝ) (θ v : ℝ) : ℝ := p.2 + ((v - p.1) * Real.sin θ) / Real.cos θ

theorem chordX {p : ℝ × ℝ} {θ v : ℝ} (hc : 0 < Real.cos θ)
    (hv : 2 * |v - p.2| < Real.cos θ * (1 - |Real.sin θ|)) (u : ℝ) :
    (|u| ≤ 1 / 2 → (midX p θ v + u, v) ∈ unitSquare p θ) ∧
    (|u| < 1 / 2 → (midX p θ v + u, v) ∈ openSquare p θ) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  have hc1 := Real.cos_le_one θ
  have e1 : ucoord p θ (midX p θ v + u, v) =
      (-((v - p.2) * Real.sin θ) / Real.cos θ + u) * Real.cos θ + (v - p.2) * Real.sin θ := by
    simp only [ucoord, midX]; ring
  have e2 : vcoord p θ (midX p θ v + u, v) =
      -(-((v - p.2) * Real.sin θ) / Real.cos θ + u) * Real.sin θ + (v - p.2) * Real.cos θ := by
    simp only [vcoord, midX]; ring
  constructor <;> intro hu
  · obtain ⟨h1, h2⟩ := chord_abs hc hcs hv hu
    refine ⟨?_, ?_⟩
    · rw [e1, h1]; nlinarith [abs_nonneg u]
    · rw [e2]; exact h2.le
  · obtain ⟨h1, h2⟩ := chord_abs hc hcs hv hu.le
    refine ⟨?_, ?_⟩
    · rw [e1, h1]; nlinarith [abs_nonneg u]
    · rw [e2]; exact h2

theorem chordY {p : ℝ × ℝ} {θ v : ℝ} (hc : 0 < Real.cos θ)
    (hv : 2 * |v - p.1| < Real.cos θ * (1 - |Real.sin θ|)) (u : ℝ) :
    (|u| ≤ 1 / 2 → (v, midY p θ v + u) ∈ unitSquare p θ) ∧
    (|u| < 1 / 2 → (v, midY p θ v + u) ∈ openSquare p θ) := by
  have hcs : Real.cos θ ^ 2 + (-Real.sin θ) ^ 2 = 1 := by
    rw [neg_sq]; exact Real.cos_sq_add_sin_sq θ
  have hc1 := Real.cos_le_one θ
  rw [← abs_neg (Real.sin θ)] at hv
  have e1 : vcoord p θ (v, midY p θ v + u) =
      (-((v - p.1) * -Real.sin θ) / Real.cos θ + u) * Real.cos θ + (v - p.1) * -Real.sin θ := by
    simp only [vcoord, midY]; ring
  have e2 : ucoord p θ (v, midY p θ v + u) =
      -(-((v - p.1) * -Real.sin θ) / Real.cos θ + u) * -Real.sin θ + (v - p.1) * Real.cos θ := by
    simp only [ucoord, midY]; ring
  constructor <;> intro hu
  · obtain ⟨h1, h2⟩ := chord_abs hc hcs hv hu
    refine ⟨?_, ?_⟩
    · rw [e2]; exact h2.le
    · rw [e1, h1]; nlinarith [abs_nonneg u]
  · obtain ⟨h1, h2⟩ := chord_abs hc hcs hv hu.le
    refine ⟨?_, ?_⟩
    · rw [e2]; exact h2
    · rw [e1, h1]; nlinarith [abs_nonneg u]

/-- Points in `[1/2, L - 1/2]` at mutual distance at least 1, with `L < m + 1`. -/
theorem spaced {ι : Type} {m : ℕ} {L : ℝ} (hL : L < m + 1) (T : Finset ι) (g : ι → ℝ)
    (hin : ∀ i ∈ T, 1 / 2 ≤ g i ∧ g i ≤ L - 1 / 2)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 ≤ |g i - g j|) : T.card ≤ m := by
  have h := Finset.card_le_card_of_injOn (s := T) (t := Finset.range m)
    (fun i => ⌊g i - 1 / 2⌋₊) (fun i hi => ?_) (fun i hi j hj hij => ?_)
  · simpa using h
  · obtain ⟨h1, h2⟩ := hin i hi
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [Nat.floor_lt (by linarith)]
    linarith
  · by_contra hne
    have h1 := hd i hi j hj hne
    have a1 := Nat.floor_le (sub_nonneg.2 (hin i hi).1)
    have a2 := Nat.lt_floor_add_one (g i - 1 / 2)
    have b1 := Nat.floor_le (sub_nonneg.2 (hin j hj).1)
    have b2 := Nat.lt_floor_add_one (g j - 1 / 2)
    dsimp only at hij
    rw [hij] at a1 a2
    have : |g i - g j| < 1 := by rw [abs_lt]; constructor <;> linarith
    linarith

/-- Among finitely many numbers in a window of width `w`, a point within `w / 2` of all. -/
theorem centre {ι : Type} {T : Finset ι} (hT : T.Nonempty) {y : ι → ℝ} {w : ℝ}
    (h : ∀ i ∈ T, ∀ j ∈ T, y i - y j < w) : ∃ v, ∀ i ∈ T, 2 * |v - y i| < w := by
  obtain ⟨a, ha, ha'⟩ := T.exists_max_image y hT
  obtain ⟨b, hb, hb'⟩ := T.exists_min_image y hT
  refine ⟨(y a + y b) / 2, fun i hi => ?_⟩
  have h1 := h a ha b hb
  have h2 := ha' i hi
  have h3 := hb' i hi
  have : |(y a + y b) / 2 - y i| < w / 2 := by rw [abs_lt]; constructor <;> linarith
  linarith

/-- A horizontal line meets at most `m` squares near their middle. -/
theorem lineY {n m : ℕ} {L v : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hL : L < m + 1) (hc : ∀ i, 0 < Real.cos (θ i)) (T : Finset (Fin n))
    (hv : ∀ i ∈ T, 2 * |v - (p i).2| < Real.cos (θ i) * (1 - |Real.sin (θ i)|)) : T.card ≤ m := by
  refine spaced hL T (fun i => midX (p i) (θ i) v) (fun i hi => ?_) (fun i hi j hj hij => ?_)
  · have h1 := P.inside i ((chordX (hc i) (hv i hi) (-(1 / 2))).1 (by rw [abs_neg, abs_of_pos]; norm_num))
    have h2 := P.inside i ((chordX (hc i) (hv i hi) (1 / 2)).1 (by rw [abs_of_pos]; norm_num))
    obtain ⟨h3, -, -, -⟩ := h1
    obtain ⟨-, h4, -, -⟩ := h2
    dsimp only at h3 h4
    constructor <;> linarith
  · by_contra hcon
    rw [not_le] at hcon
    set a := midX (p i) (θ i) v
    set b := midX (p j) (θ j) v
    have hab := abs_lt.1 hcon
    have h1 := (chordX (hc i) (hv i hi) ((b - a) / 2)).2 (by rw [abs_lt]; constructor <;> linarith)
    have h2 := (chordX (hc j) (hv j hj) ((a - b) / 2)).2 (by rw [abs_lt]; constructor <;> linarith)
    have e : midX (p i) (θ i) v + (b - a) / 2 = midX (p j) (θ j) v + (a - b) / 2 := by
      change a + (b - a) / 2 = b + (a - b) / 2; ring
    rw [e] at h1
    exact Set.disjoint_left.1 (P.disjoint i j hij) h1 h2

/-- At most `m` squares have their centre heights within a window of width `w`. -/
theorem depthY {n m : ℕ} {L w : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hL : L < m + 1) (hc : ∀ i, 0 < Real.cos (θ i))
    (hw : ∀ i, w ≤ Real.cos (θ i) * (1 - |Real.sin (θ i)|)) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, ∀ j ∈ T, (p i).2 - (p j).2 < w) : T.card ≤ m := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨v, hv⟩ := centre hne hT
  exact lineY P hL hc T fun i hi => (hv i hi).trans_le (hw i)

/-- A vertical line meets at most `m` squares near their middle. -/
theorem lineX {n m : ℕ} {L v : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hL : L < m + 1) (hc : ∀ i, 0 < Real.cos (θ i)) (T : Finset (Fin n))
    (hv : ∀ i ∈ T, 2 * |v - (p i).1| < Real.cos (θ i) * (1 - |Real.sin (θ i)|)) : T.card ≤ m := by
  refine spaced hL T (fun i => midY (p i) (θ i) v) (fun i hi => ?_) (fun i hi j hj hij => ?_)
  · have h1 := P.inside i ((chordY (hc i) (hv i hi) (-(1 / 2))).1 (by rw [abs_neg, abs_of_pos]; norm_num))
    have h2 := P.inside i ((chordY (hc i) (hv i hi) (1 / 2)).1 (by rw [abs_of_pos]; norm_num))
    obtain ⟨-, -, h3, -⟩ := h1
    obtain ⟨-, -, -, h4⟩ := h2
    dsimp only at h3 h4
    constructor <;> linarith
  · by_contra hcon
    rw [not_le] at hcon
    set a := midY (p i) (θ i) v
    set b := midY (p j) (θ j) v
    have hab := abs_lt.1 hcon
    have h1 := (chordY (hc i) (hv i hi) ((b - a) / 2)).2 (by rw [abs_lt]; constructor <;> linarith)
    have h2 := (chordY (hc j) (hv j hj) ((a - b) / 2)).2 (by rw [abs_lt]; constructor <;> linarith)
    have e : midY (p i) (θ i) v + (b - a) / 2 = midY (p j) (θ j) v + (a - b) / 2 := by
      change a + (b - a) / 2 = b + (a - b) / 2; ring
    rw [e] at h1
    exact Set.disjoint_left.1 (P.disjoint i j hij) h1 h2

/-- At most `m` squares have their centres within a vertical strip of width `w`. -/
theorem depthX {n m : ℕ} {L w : ℝ} {p : Fin n → ℝ × ℝ} {θ : Fin n → ℝ} (P : IsPacking n L p θ)
    (hL : L < m + 1) (hc : ∀ i, 0 < Real.cos (θ i))
    (hw : ∀ i, w ≤ Real.cos (θ i) * (1 - |Real.sin (θ i)|)) (T : Finset (Fin n))
    (hT : ∀ i ∈ T, ∀ j ∈ T, (p i).1 - (p j).1 < w) : T.card ≤ m := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨v, hv⟩ := centre hne hT
  exact lineX P hL hc T fun i hi => (hv i hi).trans_le (hw i)

/-- Bounds on sine and cosine for a tilt of at most `ε`. -/
structure Small (ε c s : ℝ) : Prop where
  sq : c ^ 2 + s ^ 2 = 1
  le : c ≤ 1
  ge : 1 - ε ^ 2 / 2 ≤ c
  sin : |s| ≤ ε

theorem small {ε θ : ℝ} (h : |θ| ≤ ε) : Small ε (Real.cos θ) (Real.sin θ) := by
  have h0 := abs_nonneg θ
  refine ⟨Real.cos_sq_add_sin_sq θ, Real.cos_le_one θ, ?_, ?_⟩
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h2 : θ ^ 2 ≤ ε ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ h0 h 2
    linarith
  · exact Real.abs_sin_le_abs.trans h

/-- Half width of one square along a side direction of the other. -/
theorem half_width {ε c d s t : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (A : Small ε c s)
    (B : Small ε d t) :
    1 + |s - t| - 3 * ε ^ 2 ≤ |d * c + t * s| + |-t * c + d * s| := by
  obtain ⟨s1, s2⟩ := abs_le.1 A.sin
  obtain ⟨t1, t2⟩ := abs_le.1 B.sin
  have hA := A.ge; have hA1 := A.le
  have hB := B.ge; have hB1 := B.le
  have hd : 0 ≤ d := by nlinarith
  have a1 : 1 - 2 * ε ^ 2 ≤ d * c + t * s := by nlinarith [mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hB1), mul_nonneg (add_nonneg hε hε) hε, mul_nonneg (by linarith : 0 ≤ ε - s) (by linarith : 0 ≤ ε + t), mul_nonneg (by linarith : 0 ≤ ε + s) (by linarith : 0 ≤ ε - t)]
  have a2 := le_abs_self (d * c + t * s)
  have b1 : |t * (1 - c)| ≤ ε * (ε ^ 2 / 2) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - c)]
    exact mul_le_mul B.sin (by linarith) (by linarith) hε
  have b2 : |s * (1 - d)| ≤ ε * (ε ^ 2 / 2) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - d)]
    exact mul_le_mul A.sin (by linarith) (by linarith) hε
  have b3 : |s - t| ≤ |-t * c + d * s| + |s * (1 - d)| + |t * (1 - c)| := by
    have e : s - t = (-t * c + d * s) + s * (1 - d) + -(t * (1 - c)) := by ring
    calc |s - t| = |(-t * c + d * s) + s * (1 - d) + -(t * (1 - c))| := by rw [← e]
      _ ≤ |(-t * c + d * s) + s * (1 - d)| + |-(t * (1 - c))| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; linarith [abs_add_le (-t * c + d * s) (s * (1 - d))]
  nlinarith [mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ 1 - ε)]

/-- Two disjoint squares are at least `E` apart along a side of one of them, if both half widths are large enough. -/
theorem parted {E α β : ℝ} {p q : ℝ × ℝ}
    (w1 : 2 * E - 1 ≤ |Real.cos β * Real.cos α + Real.sin β * Real.sin α| +
      |-Real.sin β * Real.cos α + Real.cos β * Real.sin α|)
    (w2 : 2 * E - 1 ≤ |Real.cos α * Real.cos β + Real.sin α * Real.sin β| +
      |-Real.sin α * Real.cos β + Real.cos α * Real.sin β|)
    (h : Disjoint (openSquare p α) (openSquare q β)) :
    ∃ c s : ℝ, (c = Real.cos α ∧ s = Real.sin α ∨ c = Real.cos β ∧ s = Real.sin β) ∧
      (E ≤ (q.1 - p.1) * c + (q.2 - p.2) * s ∨ E ≤ -(q.1 - p.1) * s + (q.2 - p.2) * c ∨
        E ≤ -(q.1 - p.1) * c - (q.2 - p.2) * s ∨ E ≤ (q.1 - p.1) * s - (q.2 - p.2) * c) := by
  have w1' : ∀ j, E - 1 / 2 ≤ Marks.hw β (Marks.side j α) := by
    intro j
    fin_cases j <;> simp only [Marks.hw, Marks.side, Marks.dt]
    · linarith
    · rw [← abs_neg (Real.cos β * -Real.sin α + _)]
      have e1 : -(Real.cos β * -Real.sin α + Real.sin β * Real.cos α) =
        -Real.sin β * Real.cos α + Real.cos β * Real.sin α := by ring
      have e2 : -Real.sin β * -Real.sin α + Real.cos β * Real.cos α =
        Real.cos β * Real.cos α + Real.sin β * Real.sin α := by ring
      rw [e1, e2]; linarith
    · rw [← abs_neg (Real.cos β * -Real.cos α + _), ← abs_neg (-Real.sin β * -Real.cos α + _)]
      have e1 : -(Real.cos β * -Real.cos α + Real.sin β * -Real.sin α) =
        Real.cos β * Real.cos α + Real.sin β * Real.sin α := by ring
      have e2 : -(-Real.sin β * -Real.cos α + Real.cos β * -Real.sin α) =
        -Real.sin β * Real.cos α + Real.cos β * Real.sin α := by ring
      rw [e1, e2]; linarith
    · rw [← abs_neg (-Real.sin β * Real.sin α + _)]
      have e1 : Real.cos β * Real.sin α + Real.sin β * -Real.cos α =
        -Real.sin β * Real.cos α + Real.cos β * Real.sin α := by ring
      have e2 : -(-Real.sin β * Real.sin α + Real.cos β * -Real.cos α) =
        Real.cos β * Real.cos α + Real.sin β * Real.sin α := by ring
      rw [e1, e2]; linarith
  have w2' : ∀ j, E - 1 / 2 ≤ Marks.hw α (Marks.side j β) := by
    intro j
    fin_cases j <;> simp only [Marks.hw, Marks.side, Marks.dt]
    · linarith
    · rw [← abs_neg (Real.cos α * -Real.sin β + _)]
      have e1 : -(Real.cos α * -Real.sin β + Real.sin α * Real.cos β) =
        -Real.sin α * Real.cos β + Real.cos α * Real.sin β := by ring
      have e2 : -Real.sin α * -Real.sin β + Real.cos α * Real.cos β =
        Real.cos α * Real.cos β + Real.sin α * Real.sin β := by ring
      rw [e1, e2]; linarith
    · rw [← abs_neg (Real.cos α * -Real.cos β + _), ← abs_neg (-Real.sin α * -Real.cos β + _)]
      have e1 : -(Real.cos α * -Real.cos β + Real.sin α * -Real.sin β) =
        Real.cos α * Real.cos β + Real.sin α * Real.sin β := by ring
      have e2 : -(-Real.sin α * -Real.cos β + Real.cos α * -Real.sin β) =
        -Real.sin α * Real.cos β + Real.cos α * Real.sin β := by ring
      rw [e1, e2]; linarith
    · rw [← abs_neg (-Real.sin α * Real.sin β + _)]
      have e1 : Real.cos α * Real.sin β + Real.sin α * -Real.cos β =
        -Real.sin α * Real.cos β + Real.cos α * Real.sin β := by ring
      have e2 : -(-Real.sin α * Real.sin β + Real.cos α * -Real.cos β) =
        Real.cos α * Real.cos β + Real.sin α * Real.sin β := by ring
      rw [e1, e2]; linarith
  by_contra hcon
  push Not at hcon
  refine Marks.overlap (fun j => ?_) (fun j => ?_) h
  · obtain ⟨h1, h2, h3, h4⟩ := hcon _ _ (Or.inl ⟨rfl, rfl⟩)
    have := w1' j
    fin_cases j <;> simp only [Marks.side, Marks.dt, Prod.fst_sub, Prod.snd_sub] at * <;> linarith
  · obtain ⟨h1, h2, h3, h4⟩ := hcon _ _ (Or.inr ⟨rfl, rfl⟩)
    have := w2' j
    fin_cases j <;> simp only [Marks.side, Marks.dt, Prod.fst_sub, Prod.snd_sub] at * <;> linarith

/-- Two disjoint nearly upright squares are separated along a side of one of them. -/
theorem apart {ε α β : ℝ} {p q : ℝ × ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 8) (hα : |α| ≤ ε) (hβ : |β| ≤ ε)
    (h : Disjoint (openSquare p α) (openSquare q β)) :
    ∃ c s E : ℝ, Small ε c s ∧ (s = Real.sin α ∨ s = Real.sin β) ∧
      E = 1 + |Real.sin α - Real.sin β| / 2 - 3 / 2 * ε ^ 2 ∧
      (E ≤ (q.1 - p.1) * c + (q.2 - p.2) * s ∨ E ≤ -(q.1 - p.1) * s + (q.2 - p.2) * c ∨
        E ≤ -(q.1 - p.1) * c - (q.2 - p.2) * s ∨ E ≤ (q.1 - p.1) * s - (q.2 - p.2) * c) := by
  have A := small hα
  have B := small hβ
  have w1 := half_width hε hε' A B
  have w2 := half_width hε hε' B A
  rw [abs_sub_comm (Real.sin β)] at w2
  obtain ⟨c, s, hcs, H⟩ := parted (E := 1 + |Real.sin α - Real.sin β| / 2 - 3 / 2 * ε ^ 2)
    (by linarith) (by linarith) h
  rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, _, A, .inl rfl, rfl, H⟩
  · exact ⟨_, _, _, B, .inr rfl, rfl, H⟩

end Theory
