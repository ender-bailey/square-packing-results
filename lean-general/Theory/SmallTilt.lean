import Theory.Fit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Small tilts gain at every size

`small_tilts`: for `k ≥ 3` and `0 < t ≤ 1 / (2 k)`, `k² - k - 1` unit squares, each upright or tilted by exactly
`t`, fit in side `k - t² + k t³`. The packing: a
staircase of upright squares in two opposite corners, and leaning stacks between them.
-/

namespace Theory

open Sq26 Finset

/-- `n` unit squares, upright or leaning to the right by `t`, lie in `R` and do not overlap. -/
def Leans (t : ℝ) (n : ℕ) (R : Set Pt) : Prop :=
  ∃ (c : Fin n → Pt) (θ : Fin n → ℝ), (∀ i, θ i = 0 ∨ θ i = -t) ∧ (∀ i, openSquare (c i) (θ i) ⊆ R) ∧
    ∀ i j, i ≠ j → Disjoint (openSquare (c i) (θ i)) (openSquare (c j) (θ j))

/-- A straight stack of `n` squares with the lower left corner `v`, leaning to the right. `C` and `s` are the
cosine and the sine of the tilt. -/
def leaning (C s : ℝ) (v : Pt) (n : ℕ) : Set Pt :=
  {z | (0 < (z.1 - v.1) * C - (z.2 - v.2) * s ∧ (z.1 - v.1) * C - (z.2 - v.2) * s < 1) ∧
    0 < (z.1 - v.1) * s + (z.2 - v.2) * C ∧ (z.1 - v.1) * s + (z.2 - v.2) * C < n}

/-- The staircase of `a` columns in the lower left corner, the first one `a` high. -/
def stairs (a : ℕ) : Set Pt :=
  {z | 0 < z.2 ∧ ∃ j : ℕ, j < a ∧ (j : ℝ) < z.1 ∧ z.1 < j + 1 ∧ z.2 < a - j}

namespace Leans

variable {t : ℝ} {n m : ℕ} {R T : Set Pt}

theorem mono (h : Leans t n R) (s : R ⊆ T) : Leans t n T := by
  obtain ⟨c, θ, h0, h1, h2⟩ := h
  exact ⟨c, θ, h0, fun i => (h1 i).trans s, h2⟩

theorem zero : Leans t 0 R :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem add (h : Leans t n R) (h' : Leans t m T) (d : Disjoint R T) : Leans t (n + m) (R ∪ T) := by
  obtain ⟨c, θ, h0, h1, h2⟩ := h
  obtain ⟨c', θ', h0', h1', h2'⟩ := h'
  refine ⟨Fin.append c c', Fin.append θ θ', fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h0 i
    · simpa using h0' i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using (h1 i).trans Set.subset_union_left
    · simpa using (h1' i).trans Set.subset_union_right
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro ne <;> simp only [Fin.append_left, Fin.append_right]
    · exact h2 i j fun e => ne (by rw [e])
    · exact d.mono (h1 i) (h1' j)
    · exact (d.mono (h1 j) (h1' i)).symm
    · exact h2' i j fun e => ne (by rw [e])

/-- Many disjoint regions. -/
theorem sum {f : ℕ → ℕ} {F : ℕ → Set Pt} (a : ℕ) (h : ∀ c < a, Leans t (f c) (F c))
    (d : ∀ c < a, ∀ e < c, Disjoint (F e) (F c)) : Leans t (∑ c ∈ range a, f c) {z | ∃ c < a, z ∈ F c} := by
  induction a with
  | zero => exact zero
  | succ a ih =>
    rw [sum_range_succ]
    refine ((ih (fun c hc => h c (by omega)) fun c hc => d c (by omega)).add (h a (by omega)) ?_).mono ?_
    · exact Set.disjoint_left.2 fun z ⟨c, hc, hz⟩ hz' => Set.disjoint_left.1 (d a (by omega) c hc) hz hz'
    · rintro z (⟨c, hc, hz⟩ | hz)
      · exact ⟨c, by omega, hz⟩
      · exact ⟨a, by omega, hz⟩

/-- Turn the picture upside down in a container of side `S`. -/
theorem flip (h : Leans t n R) (S : ℝ) : Leans t n {z | (S - z.1, S - z.2) ∈ R} := by
  obtain ⟨c, θ, h0, h1, h2⟩ := h
  have key : ∀ i z, z ∈ openSquare (S - (c i).1, S - (c i).2) (θ i) ↔
      (S - z.1, S - z.2) ∈ openSquare (c i) (θ i) := fun i z => by
    have e1 : ucoord (S - (c i).1, S - (c i).2) (θ i) z = -ucoord (c i) (θ i) (S - z.1, S - z.2) := by
      simp only [ucoord]; ring
    have e2 : vcoord (S - (c i).1, S - (c i).2) (θ i) z = -vcoord (c i) (θ i) (S - z.1, S - z.2) := by
      simp only [vcoord]; ring
    simp only [openSquare, Set.mem_ofPred_eq, e1, e2, abs_neg]
  refine ⟨fun i => (S - (c i).1, S - (c i).2), θ, h0, fun i z hz => h1 i ((key i z).1 hz), fun i j ne => ?_⟩
  exact Set.disjoint_left.2 fun z hi hj => Set.disjoint_left.1 (h2 i j ne) ((key i z).1 hi) ((key j z).1 hj)

theorem of_leaning {φ : ℝ} (h : -φ = 0 ∨ -φ = -t) (v : Pt) (n : ℕ) :
    Leans t n (leaning (Real.cos φ) (Real.sin φ) v n) := by
  have unit := Real.cos_sq_add_sin_sq φ
  let c : Fin n → Pt := fun i => (v.1 + 1 / 2 * Real.cos φ + ((i : ℕ) + 1 / 2) * Real.sin φ,
    v.2 - 1 / 2 * Real.sin φ + ((i : ℕ) + 1 / 2) * Real.cos φ)
  have e1 : ∀ i z, ucoord (c i) (-φ) z = (z.1 - v.1) * Real.cos φ - (z.2 - v.2) * Real.sin φ - 1 / 2 := fun i z => by
    simp only [ucoord, c, Real.cos_neg, Real.sin_neg]; linear_combination -(1 / 2) * unit
  have e2 : ∀ i z, vcoord (c i) (-φ) z =
      (z.1 - v.1) * Real.sin φ + (z.2 - v.2) * Real.cos φ - ((i : ℕ) + 1 / 2) := fun i z => by
    simp only [vcoord, c, Real.cos_neg, Real.sin_neg]; linear_combination -(((i : ℕ) : ℝ) + 1 / 2) * unit
  refine ⟨c, fun _ => -φ, fun _ => h, fun i z hz => ?_, fun i j ne => ?_⟩
  · have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    simp only [openSquare, Set.mem_ofPred_eq, e1, e2, abs_lt] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine Set.disjoint_left.2 fun z hi hj => ?_
    simp only [openSquare, Set.mem_ofPred_eq, e2, abs_lt] at hi hj
    have h1 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith [hi.2.1, hj.2.2]
    have h2 : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith [hj.2.1, hi.2.2]
    have h1 : (i : ℕ) < j + 1 := by exact_mod_cast h1
    have h2 : (j : ℕ) < i + 1 := by exact_mod_cast h2
    exact ne (Fin.ext (by omega))

theorem of_stairs (a : ℕ) : Leans t (∑ j ∈ range a, (a - j)) (stairs a) := by
  refine (sum (f := fun j => a - j) (F := fun j => leaning (Real.cos 0) (Real.sin 0) ((j : ℝ), 0) (a - j)) a
    (fun j _ => of_leaning (by simp) _ _) fun j hj i hi => ?_).mono ?_
  · refine Set.disjoint_left.2 fun z h h' => ?_
    simp only [leaning, Set.mem_ofPred_eq, Real.cos_zero, Real.sin_zero] at h h'
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
    linarith [h.1.2, h'.1.1]
  · rintro z ⟨j, hj, h⟩
    simp only [leaning, Set.mem_ofPred_eq, Real.cos_zero, Real.sin_zero, Nat.cast_sub hj.le] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact ⟨by linarith, j, hj, by linarith, by linarith, by linarith⟩

end Leans

section Stack

variable {C s : ℝ} {v z : Pt} {n : ℕ}

/-- How far a point of a stack is from the lower left corner. -/
theorem leaning_spread (unit : C ^ 2 + s ^ 2 = 1) (hC : 0 < C) (hs : 0 < s) (h : z ∈ leaning C s v n) :
    v.1 < z.1 ∧ z.1 < v.1 + C + n * s ∧ v.2 - s < z.2 ∧ z.2 < v.2 + n * C := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  set α := (z.1 - v.1) * C - (z.2 - v.2) * s with hα
  set β := (z.1 - v.1) * s + (z.2 - v.2) * C with hβ
  have x : z.1 = v.1 + α * C + β * s := by rw [hα, hβ]; linear_combination (v.1 - z.1) * unit
  have y : z.2 = v.2 - α * s + β * C := by rw [hα, hβ]; linear_combination (v.2 - z.2) * unit
  have p1 := mul_pos h1 hC
  have p2 := mul_lt_mul_of_pos_right h2 hC
  have p3 := mul_pos h3 hs
  have p4 := mul_lt_mul_of_pos_right h4 hs
  have p5 := mul_pos h1 hs
  have p6 := mul_lt_mul_of_pos_right h2 hs
  have p7 := mul_pos h3 hC
  have p8 := mul_lt_mul_of_pos_right h4 hC
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A stack that stands over column `c` is clear of the staircase if its foot is lifted enough. -/
theorem leaning_clear {a c : ℕ} (unit : C ^ 2 + s ^ 2 = 1) (hC : 0 < C) (hs : 0 < s) (hx : (c : ℝ) - 1 ≤ v.1)
    (hy : (a : ℝ) - c ≤ v.2 - s) (hf : 1 ≤ c → (c - v.1) * s ≤ (v.2 - (a + 1 - c)) * C) :
    Disjoint (stairs a) (leaning C s v n) := by
  refine Set.disjoint_left.2 fun z ⟨_, j, _, j1, j2, j3⟩ h => ?_
  obtain ⟨b1, _, b3, _⟩ := leaning_spread unit hC hs h
  rcases Nat.lt_or_ge j c with hj | hj
  · have e : (c : ℝ) < j + 2 := by linarith
    have e : c = j + 1 := by
      have : c < j + 2 := by exact_mod_cast e
      omega
    have ec : (c : ℝ) = j + 1 := by exact_mod_cast e
    have f := hf (by omega)
    have g := h.2.1
    -- the lower edge falls by the slope `s / C`
    have : (z.1 - v.1) * s ≤ (c - v.1) * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
    have : (z.2 - v.2) * C < ((a + 1 - c) - v.2) * C := mul_lt_mul_of_pos_right (by linarith) hC
    linarith
  · have : (c : ℝ) ≤ j := by exact_mod_cast hj
    linarith

/-- A stack upside down is a stack. -/
theorem leaning_flip (unit : C ^ 2 + s ^ 2 = 1) (S : ℝ) (h : z ∈ leaning C s v n) :
    (S - z.1, S - z.2) ∈ leaning C s (S - (v.1 + C + n * s), S - (v.2 - s + n * C)) n := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have e1 : (S - z.1 - (S - (v.1 + C + n * s))) * C - (S - z.2 - (S - (v.2 - s + n * C))) * s =
      1 - ((z.1 - v.1) * C - (z.2 - v.2) * s) := by linear_combination unit
  have e2 : (S - z.1 - (S - (v.1 + C + n * s))) * s + (S - z.2 - (S - (v.2 - s + n * C))) * C =
      n - ((z.1 - v.1) * s + (z.2 - v.2) * C) := by linear_combination (n : ℝ) * unit
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only; rw [e1]; linarith
  · dsimp only; rw [e1]; linarith
  · dsimp only; rw [e2]; linarith
  · dsimp only; rw [e2]; linarith

end Stack

/-- The lower left half of the packing: the staircase, and what lies left of a slanted line and of `x = B`. -/
def lowHalf (C s S B w : ℝ) (a : ℕ) : Set Pt :=
  {z | ((0 < z.1 ∧ z.1 < S) ∧ 0 < z.2 ∧ z.2 < S) ∧ (z ∈ stairs a ∨ (z.1 < B ∧ z.1 * C - z.2 * s < w))}

/-- The staircase with `a` columns and the `a` stacks that hang from the top wall above it. -/
theorem half_fits {t C s S d ρ w : ℝ} {a b : ℕ} (eC : C = Real.cos t) (es : s = Real.sin t) (hC : 0 < C)
    (hs : 0 < s) (hS : S = a + b + 1 - d) (hw : w = b * C * s + ρ - S * s + a) (d0 : 0 ≤ d) (ρ0 : 0 ≤ ρ)
    (key : d ≤ (b - a + 1) * (1 - C) + ρ * s) (h1 : a * s ≤ 1) (h2 : s + d ≤ 1)
    (h3 : ρ + b * s + d + (a + 1) * (1 - C) ≤ 1) : Leans t (a * (a + b)) (lowHalf C s S (a + 1 - d) w a) := by
  have unit : C ^ 2 + s ^ 2 = 1 := by rw [eC, es]; exact Real.cos_sq_add_sin_sq t
  have C1 : C ≤ 1 := by nlinarith
  have us : 1 - C ≤ s := by nlinarith
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  let y : ℕ → ℝ := fun c => S - (b + c) * C
  let x : ℕ → ℝ := fun c => (w - a + c + y c * s) / C
  have xC : ∀ c, x c * C = ρ + c * (1 - C * s) := fun c => by
    simp only [x, y]; rw [div_mul_cancel₀ _ hC.ne', hw]; ring
  have strip : ∀ c (z : Pt), z ∈ leaning C s (x c, y c) (b + c) →
      w - a + c < z.1 * C - z.2 * s ∧ z.1 * C - z.2 * s < w - a + c + 1 := fun c z h => by
    have e : x c * C = w - a + c + y c * s := div_mul_cancel₀ _ hC.ne'
    have := h.1
    dsimp only at this
    constructor <;> linarith [this.1, this.2]
  have clear : ∀ c < a, Disjoint (stairs a) (leaning C s (x c, y c) (b + c)) := fun c hc => by
    have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have ca : (c : ℝ) + 1 ≤ a := by exact_mod_cast hc
    have cs : c * s ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) hs.le).trans h1
    refine leaning_clear (c := c) unit hC hs ?_ ?_ fun _ => ?_
    · refine le_of_mul_le_mul_right ?_ hC
      rw [xC]
      nlinarith [mul_nonneg c0 (by linarith : 0 ≤ 1 - C), mul_nonneg hC.le (by linarith : 0 ≤ 1 - c * s)]
    · dsimp only [y]
      nlinarith [mul_nonneg (add_nonneg b0 c0) (by linarith : 0 ≤ 1 - C)]
    · refine le_of_mul_le_mul_right ?_ hC
      have e : (c - x c) * s * C = (c * C - (ρ + c * (1 - C * s))) * s := by rw [← xC]; ring
      dsimp only
      rw [e]
      have q1 : C - s ≤ C ^ 2 := by nlinarith
      have q2 : c * (C - s) ≤ (a - 1) * C ^ 2 :=
        (mul_le_mul_of_nonneg_left q1 c0).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg C))
      have q3 := mul_nonneg (by linarith : 0 ≤ 1 - C) (sub_nonneg.2 q2)
      have q4 := mul_nonneg (sub_nonneg.2 key) (sq_nonneg C)
      have q5 : 0 ≤ ρ * s * s ^ 2 := by positivity
      have e2 : (y c - (a + 1 - c)) * C * C - (c * C - (ρ + c * (1 - C * s))) * s =
          (1 - C) * ((a - 1) * C ^ 2 - c * (C - s)) + ((b - a + 1) * (1 - C) + ρ * s - d) * C ^ 2 +
            ρ * s * s ^ 2 := by
        simp only [y]; rw [hS]
        linear_combination (-(ρ * s) - c * C) * unit
      linarith
  have count : ∑ j ∈ range a, (a - j) + ∑ c ∈ range a, (b + c) = a * (a + b) := by
    rw [← sum_add_distrib, sum_congr rfl fun j hj => ?_, sum_const, card_range, smul_eq_mul]
    have := mem_range.1 hj
    omega
  rw [← count]
  refine ((Leans.of_stairs a).add (Leans.sum (F := fun c => leaning C s (x c, y c) (b + c)) a (fun c _ => ?_)
    fun c _ e he => ?_) ?_).mono ?_
  · rw [eC, es]; exact Leans.of_leaning (.inr rfl) _ _
  · refine Set.disjoint_left.2 fun z h h' => ?_
    have : (e : ℝ) + 1 ≤ c := by exact_mod_cast he
    linarith [(strip e z h).2, (strip c z h').1]
  · exact Set.disjoint_left.2 fun z h ⟨c, hc, h'⟩ => Set.disjoint_left.1 (clear c hc) h h'
  · rintro z (h | ⟨c, hc, h⟩)
    · obtain ⟨y0, j, hj, j1, j2, j3⟩ := h
      have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have ja : (j : ℝ) + 1 ≤ a := by exact_mod_cast hj
      exact ⟨⟨⟨by linarith, by linarith⟩, y0, by linarith⟩, .inl ⟨y0, j, hj, j1, j2, j3⟩⟩
    · have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
      have ca : (c : ℝ) + 1 ≤ a := by exact_mod_cast hc
      obtain ⟨p1, p2, p3, p4⟩ := leaning_spread unit hC hs h
      push_cast at p2 p4
      dsimp only [y] at p3 p4
      have x0 : 0 ≤ x c := by
        refine le_of_mul_le_mul_right ?_ hC
        rw [xC, zero_mul]
        nlinarith [mul_nonneg c0 (by nlinarith : 0 ≤ 1 - C * s)]
      have right : x c + C + (b + c) * s ≤ a + 1 - d := by
        refine le_of_mul_le_mul_right ?_ hC
        have e : (x c + C + (b + c) * s) * C = ρ + c + C ^ 2 + b * s * C := by linear_combination xC c
        rw [e]
        nlinarith [mul_nonneg d0 (by linarith : 0 ≤ 1 - C), mul_nonneg (mul_nonneg b0 hs.le) (by linarith : 0 ≤ 1 - C)]
      refine ⟨⟨⟨by linarith, by linarith⟩, ?_, by linarith⟩, .inr ⟨by linarith, by linarith [(strip c z h).2]⟩⟩
      nlinarith [mul_nonneg (add_nonneg b0 c0) (by linarith : 0 ≤ 1 - C)]

set_option maxHeartbeats 1600000 in
/-- The whole packing, for a saving `d` that meets three conditions. `R` is the width that is left over. -/
theorem band {t C s d ρ ρ' : ℝ} {a b : ℕ} (eC : C = Real.cos t) (es : s = Real.sin t) (hC : 9 / 10 ≤ C)
    (hs : 0 < s) (s1 : s ≤ 1 / 6) (ha : 1 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 1) (hk : (a + b + 1) * s ≤ 1 / 2)
    (d0 : 0 ≤ d) (hd : d ≤ s / 4) (ρ0 : 0 ≤ ρ) (ρ0' : 0 ≤ ρ')
    (hR : ρ + ρ' = s * C - (a + b + 1) * (1 - C) * (1 - s) - d * (C + s))
    (key : d ≤ (b - a + 1) * (1 - C) + ρ * s) (key' : d ≤ (a - b + 1) * (1 - C) + ρ' * s) :
    Leans t (a * (a + b) + b * (b + a) + (a + b - 1)) (rect 0 (a + b + 1 - d) 0 (a + b + 1 - d)) := by
  have unit : C ^ 2 + s ^ 2 = 1 := by rw [eC, es]; exact Real.cos_sq_add_sin_sq t
  have C0 : 0 < C := by linarith
  have C1 : C ≤ 1 := by nlinarith
  have A1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have AB : (a : ℝ) ≤ b := by exact_mod_cast hab
  have BA : (b : ℝ) ≤ a + 1 := by exact_mod_cast hba
  have us : 1 - C ≤ s ^ 2 := by nlinarith
  have as : a * s ≤ 1 / 4 := by nlinarith
  have bs : b * s ≤ 1 / 4 := by nlinarith
  have as0 : 0 ≤ a * s := by positivity
  have bs0 : 0 ≤ b * s := by positivity
  have au : a * (1 - C) ≤ 1 / 4 * s := by nlinarith
  have bu : b * (1 - C) ≤ 1 / 4 * s := by nlinarith
  have au0 : 0 ≤ a * (1 - C) := mul_nonneg (by linarith) (by linarith)
  have bu0 : 0 ≤ b * (1 - C) := mul_nonneg (by linarith) (by linarith)
  have u1 : 1 - C ≤ 1 / 6 * s := by nlinarith
  have dC : 0 ≤ d * (C + s) := by positivity
  have R1 : ρ + ρ' ≤ s := by
    rw [hR]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a + b + 1) (by linarith : 0 ≤ 1 - C))
      (by linarith : 0 ≤ 1 - s), mul_nonneg hs.le (by linarith : 0 ≤ 1 - C)]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = a + b + 1 - d := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = b * C * s + ρ - S * s + a := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : ℝ, w' = a * C * s + ρ' - S * s + b := ⟨_, rfl⟩
  have ww : S * C - S * s - w' = w + 1 := by rw [hw, hw', hS]; linear_combination -hR
  have P := half_fits eC es C0 hs hS hw d0 ρ0 key (by linarith) (by linarith) (by linarith)
  have Q := (half_fits eC es C0 hs (by rw [hS]; ring) hw' d0 ρ0' key' (by linarith) (by linarith)
    (by linarith)).flip S
  -- the middle stack
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = a * s + b * s * (1 - C) - a * (1 - C) - ρ - d * s := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : ℝ, e' = b * s + a * s * (1 - C) - b * (1 - C) - ρ' - d * s := ⟨_, rfl⟩
  have ds : 0 ≤ d * s := by positivity
  have bsu : b * s * (1 - C) ≤ 1 / 4 * (1 / 36) :=
    mul_le_mul bs (by nlinarith) (by linarith) (by norm_num)
  have asu : a * s * (1 - C) ≤ 1 / 4 * (1 / 36) :=
    mul_le_mul as (by nlinarith) (by linarith) (by norm_num)
  have e1 : e ≤ 3 / 10 := by linarith
  have e1' : e' ≤ 3 / 10 := by linarith
  have ee : e + e' ≤ 6 / 10 := by linarith
  set m := max 0 e
  set m' := max 0 e'
  have m0 : 0 ≤ m := le_max_left _ _
  have m0' : 0 ≤ m' := le_max_left _ _
  have me : e ≤ m := le_max_right _ _
  have me' : e' ≤ m' := le_max_right _ _
  have mm : m + m' ≤ 6 / 10 := by
    rcases max_cases 0 e with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases max_cases 0 e' with ⟨h', _⟩ | ⟨h', _⟩ <;>
      simp only [m, m', h, h'] <;> linarith
  have m1 : m ≤ 3 / 10 := max_le (by norm_num) e1
  have mms : (m + m') * s ≤ 6 / 10 * s := mul_le_mul_of_nonneg_right mm hs.le
  have ms : 0 ≤ m * s := by positivity
  have ms' : 0 ≤ m' * s := by positivity
  have n1 : ((a + b - 1 : ℕ) : ℝ) = a + b - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  set n := a + b - 1
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 + m * s := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (w + y * s) / C := ⟨_, rfl⟩
  have xC : x * C = w + y * s := by rw [hx]; exact div_mul_cancel₀ _ C0.ne'
  obtain ⟨y', hy'⟩ : ∃ y' : ℝ, y' = S - (y - s + n * C) := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x' : ℝ, x' = S - (x + C + n * s) := ⟨_, rfl⟩
  have xC' : x' * C = w' + y' * s := by
    rw [hx', hy']; linear_combination -xC + ww - unit
  have y1' : 1 + m' * s ≤ y' := by
    rw [hy', hy, hS, n1]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) (by linarith : 0 ≤ 1 - C)]
  have we : a * C - w = e + s := by rw [hw, he, hS]; ring
  have we' : b * C - w' = e' + s := by rw [hw', he', hS]; ring
  have ys : 0 ≤ y * s := mul_nonneg (by linarith) hs.le
  have ys' : 0 ≤ y' * s := mul_nonneg (by linarith) hs.le
  have ms1 := mul_le_mul_of_nonneg_right me hs.le
  have ms1' := mul_le_mul_of_nonneg_right me' hs.le
  have c1 : Disjoint (stairs a) (leaning C s (x, y) n) := by
    refine leaning_clear (c := a) unit C0 hs ?_ ?_ fun _ => ?_
    · refine le_of_mul_le_mul_right ?_ C0
      dsimp only
      rw [xC]
      linarith
    · dsimp only; linarith
    · refine le_of_mul_le_mul_right ?_ C0
      dsimp only
      have : (a - x) * s * C = (e + s - y * s) * s := by linear_combination s * we - s * xC
      have h : (y - (a + 1 - a)) * C * C - (e + s - y * s) * s = y - 1 - e * s := by
        linear_combination (y - 1) * unit
      rw [this]
      linarith
  have c2 : Disjoint (stairs b) (leaning C s (x', y') n) := by
    refine leaning_clear (c := b) unit C0 hs ?_ ?_ fun _ => ?_
    · refine le_of_mul_le_mul_right ?_ C0
      dsimp only
      rw [xC']
      linarith
    · dsimp only; linarith
    · refine le_of_mul_le_mul_right ?_ C0
      dsimp only
      have : (b - x') * s * C = (e' + s - y' * s) * s := by linear_combination s * we' - s * xC'
      have h : (y' - (b + 1 - b)) * C * C - (e' + s - y' * s) * s = y' - 1 - e' * s := by
        linear_combination (y' - 1) * unit
      rw [this]
      linarith
  have M : Leans t n (leaning C s (x, y) n) := by rw [eC, es]; exact Leans.of_leaning (.inr rfl) _ _
  have aC : C ≤ a * C := le_mul_of_one_le_left C0.le A1
  have bC : C ≤ b * C := le_mul_of_one_le_left C0.le (A1.trans AB)
  have x0 : 0 ≤ x := by
    refine le_of_mul_le_mul_right ?_ C0
    rw [xC]; linarith
  have x0' : 0 ≤ x' := by
    refine le_of_mul_le_mul_right ?_ C0
    rw [xC']; linarith
  rw [← hS]
  refine ((P.add Q ?_).add M ?_).mono ?_
  · refine Set.disjoint_left.2 fun z ⟨_, h⟩ ⟨_, h'⟩ => ?_
    dsimp only at h'
    have left : ∀ {a : ℕ} {z : Pt}, z ∈ stairs a → z.1 < a := fun {a z} ⟨_, j, hj, _, j2, _⟩ => by
      have : (j : ℝ) + 1 ≤ a := by exact_mod_cast hj
      linarith
    rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h1', h2'⟩
    · have := left h
      have := left h'
      dsimp only at this
      linarith
    · have := left h
      linarith
    · have := left h'
      dsimp only at this
      linarith
    · linarith
  · refine Set.disjoint_left.2 fun z h h' => ?_
    have f := h'.1
    have f' := leaning_flip unit S h'
    rw [← hx', ← hy'] at f'
    dsimp only at f
    rcases h with ⟨_, h | ⟨_, h⟩⟩ | ⟨_, h | ⟨_, h⟩⟩
    · exact Set.disjoint_left.1 c1 h h'
    · linarith [f.1]
    · exact Set.disjoint_left.1 c2 h f'
    · dsimp only at h
      linarith [f.2]
  · rintro z ((h | h) | h)
    · exact h.1
    · obtain ⟨⟨⟨x1, x2⟩, y1, y2⟩, _⟩ := h
      dsimp only at x1 x2 y1 y2
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨p1, p2, p3, p4⟩ := leaning_spread unit C0 hs h
      dsimp only at p1 p2 p3 p4
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

set_option maxHeartbeats 400000 in
/-- **Small tilts gain at every size.** `k² - k - 1` unit squares, each upright or tilted by exactly `t`, fit in
side `k - t² + k t³`. -/
theorem small_tilts {k : ℕ} {t : ℝ} (hk : 3 ≤ k) (t0 : 0 < t) (ht : t ≤ 1 / (2 * k)) :
    ∃ (c : Fin (k ^ 2 - k - 1) → Pt) (θ : Fin (k ^ 2 - k - 1) → ℝ), (∀ i, θ i = 0 ∨ θ i = -t) ∧
      (∀ i, unitSquare (c i) (θ i) ⊆ board (k - t ^ 2 + k * t ^ 3)) ∧
      ∀ i j, i ≠ j → Disjoint (openSquare (c i) (θ i)) (openSquare (c j) (θ j)) := by
  have K : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have kt : k * t ≤ 1 / 2 := by
    rw [le_div_iff₀ (by linarith)] at ht; linarith
  have t1 : t ≤ 1 / 6 := by nlinarith
  obtain ⟨C, eC⟩ : ∃ C : ℝ, C = Real.cos t := ⟨_, rfl⟩
  obtain ⟨s, es⟩ : ∃ s : ℝ, s = Real.sin t := ⟨_, rfl⟩
  have C2 : 1 - C ≤ t ^ 2 / 2 := by rw [eC]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have at1 : |t| ≤ 1 := by rw [abs_of_pos t0]; linarith
  have C3 : t ^ 2 / 2 - t ^ 4 * (5 / 96) ≤ 1 - C := by
    have := (abs_le.1 (Real.cos_bound at1)).2
    rw [abs_of_pos t0, ← eC] at this
    linarith
  have s2 : s ≤ t := by rw [es]; exact Real.sin_le t0.le
  have s3 : t - t ^ 3 / 6 - t ^ 4 * (5 / 96) ≤ s := by
    have := (abs_le.1 (Real.sin_bound at1)).1
    rw [abs_of_pos t0, ← es] at this
    have : t ^ 5 ≤ t ^ 4 := pow_le_pow_of_le_one t0.le (by linarith) (by norm_num)
    have : 0 < t ^ 4 := by positivity
    linarith
  have C1 : C ≤ 1 := by rw [eC]; exact Real.cos_le_one t
  have t2 : 0 < t ^ 2 := by positivity
  have t3 : t ^ 3 ≤ t ^ 2 / 6 := by nlinarith
  have t4 : t ^ 4 ≤ t ^ 3 / 6 := by nlinarith [mul_nonneg t2.le t0.le]
  have t2' : t ^ 2 ≤ t / 6 := by nlinarith
  have t30 : 0 < t ^ 3 := by positivity
  have s4 : t - t ^ 3 / 5 ≤ s := by linarith
  have s0 : 0 < s := by linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = t ^ 2 - k * t ^ 3 := ⟨_, rfl⟩
  have kt3 : k * t ^ 3 ≤ t ^ 2 / 2 := by nlinarith
  have kt3' : 3 * t ^ 3 ≤ k * t ^ 3 := mul_le_mul_of_nonneg_right K t30.le
  have d0 : 0 ≤ d := by linarith
  have d2 : d ≤ 2 * (1 - C) := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = s * C - k * (1 - C) * (1 - s) - d * (C + s) := ⟨_, rfl⟩
  have R1 : t - k * t ^ 2 / 2 - t ^ 2 - 5 / 3 * t ^ 3 ≤ R := by
    have r1 : t - 7 / 10 * t ^ 3 ≤ s * C := by nlinarith
    have r2 : k * (1 - C) * (1 - s) ≤ k * (t ^ 2 / 2) :=
      (mul_le_of_le_one_right (mul_nonneg (by linarith) (by linarith)) (by linarith)).trans
        (mul_le_mul_of_nonneg_left C2 (by linarith))
    have r3 : d * (C + s) ≤ (t ^ 2 - 3 * t ^ 3) * (1 + t) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    rw [hR]
    nlinarith
  have R0 : 0 ≤ R := by nlinarith
  have Rs : d ≤ R * s := by
    have : (t - k * t ^ 2 / 2 - t ^ 2 - 5 / 3 * t ^ 3) * (t - t ^ 3 / 5) ≤ R * s :=
      mul_le_mul R1 s4 (by linarith) R0
    refine le_trans ?_ this
    have t5 : 0 < t ^ 5 := by positivity
    have t40 : 0 < t ^ 4 := by positivity
    have : 0 ≤ (k - 3) * t ^ 3 := mul_nonneg (by linarith) t30.le
    have : 0 ≤ k * t ^ 5 := by positivity
    have : 0 ≤ t ^ 6 := by positivity
    rw [hd]
    nlinarith
  have ks : k * s ≤ 1 / 2 := (mul_le_mul_of_nonneg_left s2 (by linarith)).trans kt
  -- the two staircases
  obtain ⟨a, b, ρ, ρ', ha, hab, hba, e, ρ0, ρ0', sum, key, key'⟩ : ∃ (a b : ℕ) (ρ ρ' : ℝ), 1 ≤ a ∧ a ≤ b ∧
      b ≤ a + 1 ∧ k = a + b + 1 ∧ 0 ≤ ρ ∧ 0 ≤ ρ' ∧ ρ + ρ' = R ∧ d ≤ (b - a + 1) * (1 - C) + ρ * s ∧
      d ≤ (a - b + 1) * (1 - C) + ρ' * s := by
    rcases Nat.even_or_odd' k with ⟨m, h | h⟩
    · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
      refine ⟨a, a + 1, 0, R, by omega, by omega, le_rfl, by omega, le_rfl, R0, by ring, ?_, ?_⟩ <;> push_cast <;>
        linarith
    · exact ⟨m, m, R / 2, R / 2, by omega, le_rfl, by omega, by omega, by linarith, by linarith, by ring,
        by linarith, by linarith⟩
  have ek : (k : ℝ) = a + b + 1 := by exact_mod_cast e
  have main := band eC es (by nlinarith) s0 (by linarith) ha hab hba (by rw [← ek]; exact ks) d0 (by linarith)
    ρ0 ρ0' (by rw [sum, hR, ek]) key key'
  have count : a * (a + b) + b * (b + a) + (a + b - 1) = k ^ 2 - k - 1 := by
    obtain ⟨g, rfl⟩ : ∃ g, a = g + 1 := ⟨a - 1, by omega⟩
    have : g + 1 + b - 1 = g + b := by omega
    rw [this, e, Nat.sub_sub]
    refine (Nat.sub_eq_of_eq_add ?_).symm
    ring
  have side : (a : ℝ) + b + 1 - d = k - t ^ 2 + k * t ^ 3 := by rw [hd, ← ek]; ring
  rw [count, side] at main
  obtain ⟨c, θ, h0, h1, h2⟩ := main
  exact ⟨c, θ, h0, fun i => closed_of_open (h1 i), h2⟩

end Theory
