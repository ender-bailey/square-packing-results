import Mathlib
import MarksCheck
import Sq26Lean.Checker.Main

/-! Points, cells and cuts over the reals, in lattice units (`1 / S`). -/

namespace Marks

open SqCheck

noncomputable section

def P.toR (p : P) : ℝ × ℝ := (p.x, p.y)

/-- Hull of the corners. -/
def hullP (ps : List P) : Set (ℝ × ℝ) := convexHull ℝ {x | ∃ p ∈ ps, p.toR = x}

/-- Points within `r` of the hull, in each coordinate. -/
def Near (ps : List P) (r : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ u ∈ hullP ps, |z.1 - u.1| ≤ r ∧ |z.2 - u.2| ≤ r}

/-- The centres that a cell allows. -/
def Cell.set (c : Cell) : Set (ℝ × ℝ) := Near c.pts c.r

theorem mem_hullP {ps : List P} {p : P} (h : p ∈ ps) : p.toR ∈ hullP ps :=
  subset_convexHull ℝ _ ⟨p, h, rfl⟩

theorem convex_near (ps : List P) (r : ℝ) : Convex ℝ (Near ps r) := by
  rintro x ⟨u, hu, hu1, hu2⟩ y ⟨v, hv, hv1, hv2⟩ a b ha hb hab
  refine ⟨a • u + b • v, convex_convexHull ℝ _ hu hv ha hb hab, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [abs_le] at *
    constructor <;> nlinarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [abs_le] at *
    constructor <;> nlinarith

theorem near_nil (r : ℝ) (z : ℝ × ℝ) : z ∉ Near [] r := by
  rintro ⟨u, hu, -⟩
  simp [hullP] at hu

theorem Near.mono {ps qs : List P} {r s : ℝ} (h : ∀ u ∈ hullP ps, u ∈ Near qs s) {z : ℝ × ℝ}
    (hz : z ∈ Near ps r) : z ∈ Near qs (r + s) := by
  obtain ⟨u, hu, h1, h2⟩ := hz
  obtain ⟨v, hv, h3, h4⟩ := h u hu
  refine ⟨v, hv, ?_, ?_⟩
  · rw [abs_le] at *; constructor <;> linarith
  · rw [abs_le] at *; constructor <;> linarith

/-- A linear bound at the corners holds on the hull. -/
theorem hullP_le {ps : List P} {a b M : ℝ} (h : ∀ p ∈ ps, a * p.x + b * p.y ≤ M) {u : ℝ × ℝ}
    (hu : u ∈ hullP ps) : a * u.1 + b * u.2 ≤ M := by
  have hc : Convex ℝ {x : ℝ × ℝ | a * x.1 + b * x.2 ≤ M} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at *
    have : s * M + t * M = M := by rw [← add_mul, hst, one_mul]
    nlinarith
  exact convexHull_min (by rintro _ ⟨p, hp, rfl⟩; exact h p hp) hc hu

theorem near_le {ps : List P} {a b M r : ℝ} (h : ∀ p ∈ ps, a * p.x + b * p.y ≤ M) {z : ℝ × ℝ}
    (hz : z ∈ Near ps r) : a * z.1 + b * z.2 ≤ M + (|a| + |b|) * r := by
  obtain ⟨u, hu, h1, h2⟩ := hz
  have h0 := hullP_le h hu
  have e1 : a * (z.1 - u.1) ≤ |a| * r :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  have e2 : b * (z.2 - u.2) ≤ |b| * r :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  linarith

/-- A strict version: the bound may be strict at each corner. -/
theorem near_lt {ps : List P} {a b M r : ℝ} (h : ∀ p ∈ ps, a * p.x + b * p.y < M) {z : ℝ × ℝ}
    (hz : z ∈ Near ps r) : a * z.1 + b * z.2 < M + (|a| + |b|) * r := by
  cases ps with
  | nil => exact absurd hz (near_nil _ _)
  | cons q qs =>
    obtain ⟨m, hm, hmax⟩ := Set.exists_max_image {p | p ∈ q :: qs}
      (fun p : P => a * (p.x : ℝ) + b * p.y) (List.finite_toSet _) ⟨q, by simp⟩
    have := near_le (M := a * (m.x : ℝ) + b * m.y) hmax hz
    have := h m hm
    linarith

/-! ### Directions -/

/-- `d . z` with the shift that makes it a sum of natural numbers. -/
def Dir.shift (d : Dir) : ℝ :=
  (if d.vec.1 < 0 then (d.ax : ℝ) * H else 0) + (if d.vec.2 < 0 then (d.ay : ℝ) * H else 0)

def Dir.dotR (d : Dir) (z : ℝ × ℝ) : ℝ := (d.vec.1 : ℝ) * z.1 + (d.vec.2 : ℝ) * z.2 + d.shift

theorem Dir.abs_vec (d : Dir) : |(d.vec.1 : ℝ)| + |(d.vec.2 : ℝ)| = d.ax + d.ay := by
  unfold Dir.vec
  split <;> simp [abs_of_nonneg]

theorem Dir.dot_eq (d : Dir) {p : P} (hx : p.x ≤ H) (hy : p.y ≤ H) :
    (d.dot p : ℝ) = d.dotR p.toR := by
  have hz (k : ℕ) : (if (-(k : ℤ)) < 0 then (k : ℝ) * H else 0) = k * H := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · rw [ite_eq_left (by omega)]
  have hz' (k : ℕ) : (if ((k : ℤ)) < 0 then (k : ℝ) * H else 0) = 0 := ite_eq_right (by omega)
  unfold Dir.dotR Dir.shift Dir.vec Dir.dot P.toR
  split <;> simp only [hz, hz'] <;> push_cast [Nat.cast_sub hx, Nat.cast_sub hy] <;> ring

theorem inBox_iff {ps : List P} : inBox ps = true ↔ ∀ p ∈ ps, p.x ≤ H ∧ p.y ≤ H := by
  simp [inBox, List.all_eq_true]

theorem dotR_comb (d : Dir) (α β : ℝ) (x y : ℝ × ℝ) (h : α + β = 1) :
    d.dotR (α • x + β • y) = α * d.dotR x + β * d.dotR y := by
  simp only [Dir.dotR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (-(d.shift)) * h

/-! ### Cutting -/

theorem between_near (p q u w : ℕ) (hu : u ≤ w) (hw : 0 < w) :
    |(between p q u w : ℝ) - (p + (q - p) * (u / w : ℝ))| ≤ 1 := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have key (k : ℕ) : ((k * u / w : ℕ) : ℝ) ≤ k * (u / w : ℝ) ∧
      (k : ℝ) * (u / w : ℝ) < ((k * u / w : ℕ) : ℝ) + 1 := by
    have h1 : ((k * u / w : ℕ) : ℝ) ≤ ((k * u : ℕ) : ℝ) / w := Nat.cast_div_le
    have h2 : ((k * u : ℕ) : ℝ) / w < ((k * u / w : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hw']
      have h3 := Nat.div_add_mod (k * u) w
      have h4 := Nat.mod_lt (k * u) hw
      have h5 : k * u < (k * u / w + 1) * w := by nlinarith
      exact_mod_cast h5
    push_cast at h1 h2
    rw [mul_div_assoc] at h1 h2
    exact ⟨h1, h2⟩
  unfold between
  split_ifs with h
  · obtain ⟨h1, h2⟩ := key (q - p)
    rw [Nat.cast_sub h] at h1 h2
    push_cast
    rw [abs_le]; constructor <;> linarith
  · have h' : q ≤ p := by omega
    obtain ⟨h1, h2⟩ := key (p - q)
    have h3 : (p - q) * u / w ≤ p :=
      (Nat.div_le_of_le_mul (by nlinarith [Nat.mul_le_mul_left (p - q) hu])).trans (Nat.sub_le p q)
    rw [Nat.cast_sub h'] at h1 h2
    rw [Nat.cast_sub h3, abs_le]
    constructor <;> linarith

theorem foldl_min {α : Type} (f : α → ℕ) (zs : List α) (z : α) :
    (∀ i ∈ z :: zs, zs.foldl (fun m w => Nat.min m (f w)) (f z) ≤ f i) ∧
      ∃ i ∈ z :: zs, zs.foldl (fun m w => Nat.min m (f w)) (f z) = f i := by
  have gen : ∀ (zs : List α) (m : ℕ),
      zs.foldl (fun m w => Nat.min m (f w)) m ≤ m ∧
      (∀ i ∈ zs, zs.foldl (fun m w => Nat.min m (f w)) m ≤ f i) ∧
      (zs.foldl (fun m w => Nat.min m (f w)) m = m ∨
        ∃ i ∈ zs, zs.foldl (fun m w => Nat.min m (f w)) m = f i) := by
    intro zs
    induction zs with
    | nil => intro m; simp
    | cons w ws ih =>
      intro m
      obtain ⟨h1, h2, h3⟩ := ih (Nat.min m (f w))
      have a1 : Nat.min m (f w) ≤ m := Nat.min_le_left _ _
      have a2 : Nat.min m (f w) ≤ f w := Nat.min_le_right _ _
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
      refine ⟨h1.trans a1, ⟨h1.trans a2, h2⟩, ?_⟩
      rcases h3 with h3 | h3
      · rcases Nat.le_total m (f w) with h | h
        · left; rw [h3]; exact Nat.min_eq_left h
        · right; left; rw [h3]; exact Nat.min_eq_right h
      · right; right; exact h3
  obtain ⟨h1, h2, h3⟩ := gen zs (f z)
  simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
  exact ⟨⟨h1, h2⟩, h3⟩

theorem foldl_max {α : Type} (f : α → ℕ) (zs : List α) (z : α) :
    (∀ i ∈ z :: zs, f i ≤ zs.foldl (fun m w => Nat.max m (f w)) (f z)) ∧
      ∃ i ∈ z :: zs, zs.foldl (fun m w => Nat.max m (f w)) (f z) = f i := by
  have gen : ∀ (zs : List α) (m : ℕ),
      m ≤ zs.foldl (fun m w => Nat.max m (f w)) m ∧
      (∀ i ∈ zs, f i ≤ zs.foldl (fun m w => Nat.max m (f w)) m) ∧
      (zs.foldl (fun m w => Nat.max m (f w)) m = m ∨
        ∃ i ∈ zs, zs.foldl (fun m w => Nat.max m (f w)) m = f i) := by
    intro zs
    induction zs with
    | nil => intro m; simp
    | cons w ws ih =>
      intro m
      obtain ⟨h1, h2, h3⟩ := ih (Nat.max m (f w))
      have a1 : m ≤ Nat.max m (f w) := Nat.le_max_left _ _
      have a2 : f w ≤ Nat.max m (f w) := Nat.le_max_right _ _
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
      refine ⟨a1.trans h1, ⟨a2.trans h1, h2⟩, ?_⟩
      rcases h3 with h3 | h3
      · rcases Nat.le_total m (f w) with h | h
        · right; left; rw [h3]; exact Nat.max_eq_right h
        · left; rw [h3]; exact Nat.max_eq_left h
      · right; right; exact h3
  obtain ⟨h1, h2, h3⟩ := gen zs (f z)
  simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
  exact ⟨⟨h1, h2⟩, h3⟩

/-- Points on a line, each known to within 1: the extreme coordinates give the two outermost
points to within 1, so every point is within 1 of the segment between those. -/
theorem outer_segment {T : Type} {I : Set T} (hI : I.Finite) (Z : T → ℝ × ℝ) {a b K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a * a + b * b)
    (hZ : ∀ i ∈ I, a * (Z i).1 + b * (Z i).2 = K) {x0 x1 y0 y1 : ℝ}
    (h0 : ∀ i ∈ I, x0 ≤ (Z i).1 + 1) (h0' : ∃ i ∈ I, (Z i).1 - 1 ≤ x0)
    (h1 : ∀ i ∈ I, (Z i).1 - 1 ≤ x1) (h1' : ∃ i ∈ I, x1 ≤ (Z i).1 + 1)
    (h2 : ∀ i ∈ I, y0 ≤ (Z i).2 + 1) (h2' : ∃ i ∈ I, (Z i).2 - 1 ≤ y0)
    (h3 : ∀ i ∈ I, (Z i).2 - 1 ≤ y1) (h3' : ∃ i ∈ I, y1 ≤ (Z i).2 + 1) {i : T} (hi : i ∈ I) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ |(Z i).1 - ((1 - t) * x0 + t * x1)| ≤ 1 ∧
      |(Z i).2 - ((1 - t) * y1 + t * y0)| ≤ 1 := by
  set s : T → ℝ := fun j => (b * (Z j).1 - a * (Z j).2) / (a * a + b * b) with hs
  have es : ∀ j, s j * (a * a + b * b) = b * (Z j).1 - a * (Z j).2 := fun j =>
    div_mul_cancel₀ _ hab.ne'
  have hx : ∀ j ∈ I, ∀ k ∈ I, (Z j).1 - (Z k).1 = b * (s j - s k) := by
    intro j hj k hk
    have e1 := hZ j hj
    have e2 := hZ k hk
    apply mul_right_cancel₀ hab.ne'
    linear_combination a * (e1 - e2) - b * (es j - es k)
  have hy : ∀ j ∈ I, ∀ k ∈ I, (Z j).2 - (Z k).2 = -(a * (s j - s k)) := by
    intro j hj k hk
    have e1 := hZ j hj
    have e2 := hZ k hk
    apply mul_right_cancel₀ hab.ne'
    linear_combination b * (e1 - e2) + a * (es j - es k)
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image I s hI ⟨i, hi⟩
  obtain ⟨M, hM, hmax⟩ := Set.exists_max_image I s hI ⟨i, hi⟩
  -- the corners are within 1 of the outermost points
  have c0 : (Z m).1 - 1 ≤ x0 := by
    obtain ⟨j, hj, h⟩ := h0'
    have := hx j hj m hm
    have := mul_nonneg hb (sub_nonneg.2 (hmin j hj))
    linarith
  have c1 : x1 ≤ (Z M).1 + 1 := by
    obtain ⟨j, hj, h⟩ := h1'
    have := hx M hM j hj
    have := mul_nonneg hb (sub_nonneg.2 (hmax j hj))
    linarith
  have c2 : (Z M).2 - 1 ≤ y0 := by
    obtain ⟨j, hj, h⟩ := h2'
    have := hy M hM j hj
    have := mul_nonneg ha (sub_nonneg.2 (hmax j hj))
    linarith
  have c3 : y1 ≤ (Z m).2 + 1 := by
    obtain ⟨j, hj, h⟩ := h3'
    have := hy j hj m hm
    have := mul_nonneg ha (sub_nonneg.2 (hmin j hj))
    linarith
  have d0 := h0 m hm
  have d1 := h1 M hM
  have d2 := h2 M hM
  have d3 := h3 m hm
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ s i = (1 - t) * s m + t * s M := by
    have a1 := hmin i hi
    have a2 := hmax i hi
    rcases (a1.trans a2).eq_or_lt with h | h
    · exact ⟨0, le_refl _, zero_le_one, by linarith⟩
    · have hd : 0 < s M - s m := sub_pos.2 h
      refine ⟨(s i - s m) / (s M - s m), div_nonneg (by linarith) hd.le,
        (div_le_one hd).2 (by linarith), ?_⟩
      field_simp
      ring
  have ex : (Z i).1 = (1 - t) * (Z m).1 + t * (Z M).1 := by
    have e1 := hx i hi m hm
    have e2 := hx M hM m hm
    rw [ht] at e1
    linear_combination e1 - t * e2
  have ey : (Z i).2 = (1 - t) * (Z m).2 + t * (Z M).2 := by
    have e1 := hy i hi m hm
    have e2 := hy M hM m hm
    rw [ht] at e1
    linear_combination e1 - t * e2
  have ht1' : 0 ≤ 1 - t := by linarith
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · rw [ex, abs_le]; constructor <;> nlinarith
  · rw [ey, abs_le]; constructor <;> nlinarith

/-- The exact crossing point for corners at distances `u` and `v` from the line. -/
def crossing (p q : P) (u v : ℝ) : ℝ × ℝ :=
  ((p.x : ℝ) + (q.x - p.x) * (u / (u + v)), (p.y : ℝ) + (q.y - p.y) * (u / (u + v)))

theorem ends_sound (l : Line) {lo hi : List (ℕ × P)} (hlo : ∀ a ∈ lo, 0 < a.1 ∧
      l.d.dotR a.2.toR = l.c - a.1) (hhi : ∀ a ∈ hi, 0 < a.1 ∧ l.d.dotR a.2.toR = l.c + a.1)
    {a b : ℕ × P} (ha : a ∈ lo) (hb : b ∈ hi) :
    crossing a.2 b.2 a.1 b.1 ∈ Near (ends l lo hi) 1 := by
  -- the points, indexed by pairs of corners
  set I : Set ((ℕ × P) × (ℕ × P)) := {i | i.1 ∈ lo ∧ i.2 ∈ hi} with hI
  have hfin : I.Finite := (List.finite_toSet lo).prod (List.finite_toSet hi)
  set Z : (ℕ × P) × (ℕ × P) → ℝ × ℝ := fun i => crossing i.1.2 i.2.2 i.1.1 i.2.1 with hZ
  set z : (ℕ × P) × (ℕ × P) → P := fun i =>
    ⟨between i.1.2.x i.2.2.x i.1.1 (i.1.1 + i.2.1), between i.1.2.y i.2.2.y i.1.1 (i.1.1 + i.2.1)⟩
    with hz
  have hzx : ∀ i ∈ I, |((z i).x : ℝ) - (Z i).1| ≤ 1 := by
    intro i hi
    have := between_near i.1.2.x i.2.2.x i.1.1 (i.1.1 + i.2.1) (Nat.le_add_right _ _)
      (Nat.add_pos_left (hlo _ hi.1).1 _)
    simpa [hz, hZ, crossing] using this
  have hzy : ∀ i ∈ I, |((z i).y : ℝ) - (Z i).2| ≤ 1 := by
    intro i hi
    have := between_near i.1.2.y i.2.2.y i.1.1 (i.1.1 + i.2.1) (Nat.le_add_right _ _)
      (Nat.add_pos_left (hlo _ hi.1).1 _)
    simpa [hz, hZ, crossing] using this
  have hline : ∀ i ∈ I, (l.d.vec.1 : ℝ) * (Z i).1 + (l.d.vec.2 : ℝ) * (Z i).2 + l.d.shift = l.c := by
    intro i hi
    obtain ⟨h1, h2⟩ := hlo _ hi.1
    obtain ⟨h3, h4⟩ := hhi _ hi.2
    have h1' : (0 : ℝ) < i.1.1 := by exact_mod_cast h1
    have h3' : (0 : ℝ) < i.2.1 := by exact_mod_cast h3
    have hne : ((i.1.1 : ℝ) + i.2.1) ≠ 0 := by positivity
    simp only [Dir.dotR, P.toR] at h2 h4
    simp only [hZ, crossing]
    have e : (i.1.1 : ℝ) / (i.1.1 + i.2.1) * (i.1.1 + i.2.1) = i.1.1 := div_mul_cancel₀ _ hne
    linear_combination (1 - (i.1.1 : ℝ) / (i.1.1 + i.2.1)) * h2 +
      ((i.1.1 : ℝ) / (i.1.1 + i.2.1)) * h4 + e
  have hne0 : (l.d.vec.1 : ℝ) ≠ 0 ∨ (l.d.vec.2 : ℝ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hlo _ ha
    obtain ⟨h3, h4⟩ := hhi _ hb
    have h1' : (0 : ℝ) < a.1 := by exact_mod_cast h1
    have h3' : (0 : ℝ) < b.1 := by exact_mod_cast h3
    simp only [Dir.dotR, hcon.1, hcon.2] at h2 h4
    linarith
  -- the list of rounded points
  have hmem : ∀ w, w ∈ (lo.flatMap fun (u, p) => hi.map fun (v, q) =>
      (⟨between p.x q.x u (u + v), between p.y q.y u (u + v)⟩ : P)) ↔ ∃ i ∈ I, w = z i := by
    intro w
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.1, hi.1, i.2, hi.2, rfl⟩
  have hab : (a, b) ∈ I := ⟨ha, hb⟩
  unfold ends
  dsimp only
  split
  · rename_i h
    have := (hmem (z (a, b))).2 ⟨_, hab, rfl⟩
    rw [h] at this
    simp at this
  · rename_i w ws h
    rw [h] at hmem
    obtain ⟨x0l, x0m⟩ := foldl_min P.x ws w
    obtain ⟨x1l, x1m⟩ := foldl_max P.x ws w
    obtain ⟨y0l, y0m⟩ := foldl_min P.y ws w
    obtain ⟨y1l, y1m⟩ := foldl_max P.y ws w
    set x0 := ws.foldl (fun m z => Nat.min m z.x) w.x
    set x1 := ws.foldl (fun m z => Nat.max m z.x) w.x
    set y0 := ws.foldl (fun m z => Nat.min m z.y) w.y
    set y1 := ws.foldl (fun m z => Nat.max m z.y) w.y
    have g0 : ∀ i ∈ I, (x0 : ℝ) ≤ (Z i).1 + 1 := fun i hi => by
      have h1 : (x0 : ℝ) ≤ (z i).x := by exact_mod_cast x0l _ ((hmem _).2 ⟨i, hi, rfl⟩)
      have := (abs_le.1 (hzx i hi)).2
      linarith
    have g1 : ∀ i ∈ I, (Z i).1 - 1 ≤ (x1 : ℝ) := fun i hi => by
      have h1 : ((z i).x : ℝ) ≤ x1 := by exact_mod_cast x1l _ ((hmem _).2 ⟨i, hi, rfl⟩)
      have := (abs_le.1 (hzx i hi)).1
      linarith
    have g2 : ∀ i ∈ I, (y0 : ℝ) ≤ (Z i).2 + 1 := fun i hi => by
      have h1 : (y0 : ℝ) ≤ (z i).y := by exact_mod_cast y0l _ ((hmem _).2 ⟨i, hi, rfl⟩)
      have := (abs_le.1 (hzy i hi)).2
      linarith
    have g3 : ∀ i ∈ I, (Z i).2 - 1 ≤ (y1 : ℝ) := fun i hi => by
      have h1 : ((z i).y : ℝ) ≤ y1 := by exact_mod_cast y1l _ ((hmem _).2 ⟨i, hi, rfl⟩)
      have := (abs_le.1 (hzy i hi)).1
      linarith
    have g0' : ∃ i ∈ I, (Z i).1 - 1 ≤ (x0 : ℝ) := by
      obtain ⟨r, hr, e⟩ := x0m
      obtain ⟨i, hi, rfl⟩ := (hmem r).1 hr
      exact ⟨i, hi, by rw [e]; have := (abs_le.1 (hzx i hi)).1; linarith⟩
    have g1' : ∃ i ∈ I, (x1 : ℝ) ≤ (Z i).1 + 1 := by
      obtain ⟨r, hr, e⟩ := x1m
      obtain ⟨i, hi, rfl⟩ := (hmem r).1 hr
      exact ⟨i, hi, by rw [e]; have := (abs_le.1 (hzx i hi)).2; linarith⟩
    have g2' : ∃ i ∈ I, (Z i).2 - 1 ≤ (y0 : ℝ) := by
      obtain ⟨r, hr, e⟩ := y0m
      obtain ⟨i, hi, rfl⟩ := (hmem r).1 hr
      exact ⟨i, hi, by rw [e]; have := (abs_le.1 (hzy i hi)).1; linarith⟩
    have g3' : ∃ i ∈ I, (y1 : ℝ) ≤ (Z i).2 + 1 := by
      obtain ⟨r, hr, e⟩ := y1m
      obtain ⟨i, hi, rfl⟩ := (hmem r).1 hr
      exact ⟨i, hi, by rw [e]; have := (abs_le.1 (hzy i hi)).2; linarith⟩
    have fin : ∀ (E F : P) (t : ℝ), 0 ≤ t → t ≤ 1 →
        |(Z (a, b)).1 - ((1 - t) * E.x + t * F.x)| ≤ 1 →
        |(Z (a, b)).2 - ((1 - t) * E.y + t * F.y)| ≤ 1 → Z (a, b) ∈ Near [E, F] 1 := by
      intro E F t h0 h1 hx hy
      refine ⟨(1 - t) • E.toR + t • F.toR, convex_convexHull ℝ _ (mem_hullP (by simp))
        (mem_hullP (by simp)) (by linarith) h0 (by ring), ?_, ?_⟩
      · simpa [P.toR] using hx
      · simpa [P.toR] using hy
    have pos : ∀ σ : ℝ, σ * σ = 1 → ((l.d.vec.1 : ℝ) = σ * l.d.ax) →
        ((l.d.vec.2 : ℝ) = σ * l.d.ay ∨ (l.d.vec.2 : ℝ) = -(σ * l.d.ay)) →
        (0 : ℝ) < (l.d.ax : ℝ) * l.d.ax + (l.d.ay : ℝ) * l.d.ay := by
      intro σ hσ e1 e2
      have a1 : (0 : ℝ) ≤ l.d.ax := Nat.cast_nonneg _
      have a2 : (0 : ℝ) ≤ l.d.ay := Nat.cast_nonneg _
      rcases hne0 with h | h
      · have : (l.d.ax : ℝ) ≠ 0 := fun h0 => h (by rw [e1, h0, mul_zero])
        have := mul_self_pos.2 this
        nlinarith [mul_self_nonneg (l.d.ay : ℝ)]
      · have : (l.d.ay : ℝ) ≠ 0 := fun h0 => h (by rcases e2 with e | e <;> rw [e, h0] <;> simp)
        have := mul_self_pos.2 this
        nlinarith [mul_self_nonneg (l.d.ax : ℝ)]
    split
    · rename_i hq
      obtain ⟨σ, hσ, e1, e2⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ (l.d.vec.1 : ℝ) = σ * l.d.ax ∧
          (l.d.vec.2 : ℝ) = σ * l.d.ay := by
        rcases (by simpa using hq : l.d.q = 0 ∨ l.d.q = 2) with h | h
        · exact ⟨1, by norm_num, by simp [Dir.vec, h], by simp [Dir.vec, h]⟩
        · exact ⟨-1, by norm_num, by simp [Dir.vec, h], by simp [Dir.vec, h]⟩
      obtain ⟨t, t0, t1, hx, hy⟩ := outer_segment hfin Z (K := σ * (l.c - l.d.shift))
        (Nat.cast_nonneg l.d.ax) (Nat.cast_nonneg l.d.ay) (pos σ hσ e1 (Or.inl e2))
        (fun i hi => by
          have := hline i hi
          rw [e1, e2] at this
          linear_combination σ * this - ((l.d.ax : ℝ) * (Z i).1 + l.d.ay * (Z i).2) * hσ)
        g0 g0' g1 g1' g2 g2' g3 g3' hab
      exact fin ⟨x0, y1⟩ ⟨x1, y0⟩ t t0 t1 hx hy
    · rename_i hq
      obtain ⟨σ, hσ, e1, e2⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ (l.d.vec.1 : ℝ) = σ * l.d.ax ∧
          (l.d.vec.2 : ℝ) = -(σ * l.d.ay) := by
        have hq' : l.d.q ≠ 0 ∧ l.d.q ≠ 2 := by simpa using hq
        by_cases h : l.d.q = 1
        · exact ⟨-1, by norm_num, by simp [Dir.vec, h], by simp [Dir.vec, h]⟩
        · have hv : l.d.vec = ((l.d.ax : ℤ), -(l.d.ay : ℤ)) := by
            unfold Dir.vec
            split <;> first | rfl | (exfalso; omega)
          exact ⟨1, by norm_num, by simp [hv], by simp [hv]⟩
      obtain ⟨t, t0, t1, hx, hy⟩ := outer_segment hfin (fun i => ((Z i).1, -(Z i).2))
        (x0 := (x0 : ℝ)) (x1 := (x1 : ℝ)) (y0 := -(y1 : ℝ)) (y1 := -(y0 : ℝ))
        (K := σ * (l.c - l.d.shift))
        (Nat.cast_nonneg l.d.ax) (Nat.cast_nonneg l.d.ay) (pos σ hσ e1 (Or.inr e2))
        (fun i hi => by
          have := hline i hi
          rw [e1, e2] at this
          linear_combination σ * this - ((l.d.ax : ℝ) * (Z i).1 - l.d.ay * (Z i).2) * hσ)
        g0 g0' g1 g1' (fun i hi => by have := g3 i hi; dsimp only; linarith)
        (by obtain ⟨i, hi, h⟩ := g3'; exact ⟨i, hi, by dsimp only; linarith⟩)
        (fun i hi => by have := g2 i hi; dsimp only; linarith)
        (by obtain ⟨i, hi, h⟩ := g2'; exact ⟨i, hi, by dsimp only; linarith⟩) hab
      refine fin ⟨x0, y0⟩ ⟨x1, y1⟩ t t0 t1 hx ?_
      dsimp only at hy ⊢
      rw [abs_le] at hy ⊢
      constructor <;> linarith [hy.1, hy.2]

theorem Near.subset {ps qs : List P} (h : ∀ p ∈ ps, p ∈ qs) {r : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ Near ps r) : z ∈ Near qs r := by
  obtain ⟨u, hu, h1⟩ := hz
  exact ⟨u, convexHull_mono (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, h p hp, rfl⟩) hu, h1⟩

theorem mem_near {ps : List P} {p : P} (h : p ∈ ps) {r : ℝ} (hr : 0 ≤ r) : p.toR ∈ Near ps r :=
  ⟨p.toR, mem_hullP h, by simpa using hr, by simpa using hr⟩

end

end Marks
