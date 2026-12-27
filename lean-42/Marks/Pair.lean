import Marks.Env

/-! The pair rule never loses a possible pose. -/

namespace Marks

open SqCheck

noncomputable section

/-- A centre in lattice units. -/
def lat (c : ℝ × ℝ) : ℝ × ℝ := (S * c.1, S * c.2)

theorem allBelow_iff {f : ℕ → Bool} {n : ℕ} : allBelow f n = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem le_maxBelow (f : ℕ → ℕ) {n i : ℕ} (h : i < n) : f i ≤ maxBelow f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [maxBelow]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (ih h).trans (Nat.le_max_right _ _)
    · exact Nat.le_max_left _ _

theorem getD_map_range {α : Type} (f : ℕ → α) (n i : ℕ) (d : α) (h : i < n) :
    ((Array.range n).map f).getD i d = f i := by
  simp [Array.getD, h]

theorem getD_map' {α β : Type} (f : α → β) (xs : Array α) (i : ℕ) (d : α) (d' : β)
    (h : i < xs.size) : (xs.map f).getD i d' = f (xs.getD i d) := by
  simp [Array.getD, h]

theorem lt_size_of_mem {t : Tile} {a : ℕ} {z : ℝ × ℝ} (hz : z ∈ (t.getD a noCell).set) :
    a < t.size := by
  by_contra hn
  have : t.getD a noCell = noCell := by simp [Array.getD, hn]
  rw [this] at hz
  exact near_nil _ _ hz

/-! ### Machine words -/

theorem foldl_word (f : P → UInt64) (g : P → ℕ) (ps : List P) :
    ∀ (m : UInt64) (k : ℕ), m.toNat = k → (∀ p ∈ ps, (f p).toNat = g p) →
      (ps.foldl (fun m p => max m (f p)) m).toNat = ps.foldl (fun m p => Nat.max m (g p)) k := by
  induction ps with
  | nil => intro m k h _; exact h
  | cons p ps ih =>
    intro m k h hp
    rw [List.foldl_cons, List.foldl_cons]
    refine ih _ _ ?_ fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have e1 := hp p List.mem_cons_self
    show (if m ≤ f p then f p else m).toNat = max k (g p)
    rw [← e1, ← h]
    split_ifs with hle
    · exact (max_eq_right (UInt64.le_iff_toNat_le.1 hle)).symm
    · exact (max_eq_left (not_le.1 fun h' => hle (UInt64.le_iff_toNat_le.2 h')).le).symm

theorem word_dot {a b x y : ℕ} (ha : a < 1073741824) (hb : b < 1073741824) (hx : x ≤ H) (hy : y ≤ H)
    {X Y : UInt64} (hX : X.toNat = x) (hY : Y.toNat = y) :
    (a.toUInt64 * X + b.toUInt64 * Y).toNat = a * x + b * y := by
  have h1 : a * x ≤ 1073741824 * 268435456 := Nat.mul_le_mul ha.le hx
  have h2 : b * y ≤ 1073741824 * 268435456 := Nat.mul_le_mul hb.le hy
  have ea : a.toUInt64.toNat = a := UInt64.toNat_ofNat_of_lt' (by norm_num [UInt64.size]; omega)
  have eb : b.toUInt64.toNat = b := UInt64.toNat_ofNat_of_lt' (by norm_num [UInt64.size]; omega)
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, ea, eb, hX, hY]
  omega

theorem word_of {x : ℕ} (hx : x ≤ H) : x.toUInt64.toNat = x :=
  UInt64.toNat_ofNat_of_lt' (by unfold H at hx; norm_num [UInt64.size]; omega)

theorem word_sub {x : ℕ} (hx : x ≤ H) : ((268435456 : UInt64) - x.toUInt64).toNat = H - x := by
  have e := word_of hx
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; exact hx), e]
  rfl

theorem topW_eq (d : Dir) (p : P) (ps : List P) (ha : d.ax < 1073741824) (hb : d.ay < 1073741824)
    (hp : ∀ q ∈ p :: ps, q.x ≤ H ∧ q.y ≤ H) : d.topW p ps = d.topN p ps := by
  have hs : ∀ x, H - x ≤ H := fun x => Nat.sub_le _ _
  unfold Dir.topW Dir.topN Dir.dot
  dsimp only
  have h0 := hp p List.mem_cons_self
  have hr : ∀ q ∈ ps, q.x ≤ H ∧ q.y ≤ H := fun q hq => hp q (List.mem_cons_of_mem _ hq)
  split
  · exact foldl_word _ _ _ _ _ (by obtain ⟨h1, h2⟩ := h0; exact word_dot ha hb h1 h2 (word_of h1) (word_of h2))
      fun q hq => by obtain ⟨h1, h2⟩ := hr q hq; exact word_dot ha hb h1 h2 (word_of h1) (word_of h2)
  · exact foldl_word _ _ _ _ _ (by obtain ⟨h1, h2⟩ := h0; exact word_dot ha hb (hs _) h2 (word_sub h1) (word_of h2))
      fun q hq => by obtain ⟨h1, h2⟩ := hr q hq; exact word_dot ha hb (hs _) h2 (word_sub h1) (word_of h2)
  · exact foldl_word _ _ _ _ _ (by obtain ⟨h1, h2⟩ := h0; exact word_dot ha hb (hs _) (hs _) (word_sub h1) (word_sub h2))
      fun q hq => by obtain ⟨h1, h2⟩ := hr q hq; exact word_dot ha hb (hs _) (hs _) (word_sub h1) (word_sub h2)
  · exact foldl_word _ _ _ _ _ (by obtain ⟨h1, h2⟩ := h0; exact word_dot ha hb h1 (hs _) (word_of h1) (word_sub h2))
      fun q hq => by obtain ⟨h1, h2⟩ := hr q hq; exact word_dot ha hb h1 (hs _) (word_of h1) (word_sub h2)

theorem top_eq (d : Dir) (p : P) (ps : List P) :
    d.top (inBox (p :: ps)) p ps = ps.foldl (fun m p => Nat.max m (d.dot p)) (d.dot p) := by
  unfold Dir.top
  split_ifs with h
  · simp only [Bool.and_eq_true, Nat.blt_eq] at h
    exact topW_eq d p ps h.1.2 h.2 (inBox_iff.1 h.1.1)
  · rfl

/-! ### Trying a direction on a box first -/

theorem le_leastOf (f : P → ℕ) (p : P) (ps : List P) : ∀ q ∈ p :: ps, leastOf f p ps ≤ f q :=
  (foldl_min f ps p).1

theorem badPairF_sound {e : Env} {lim : Array ℕ} {c : Cell} (h : badPairF e lim c = true) :
    badPair e lim c = true := by
  obtain ⟨pts, r⟩ := c
  cases pts with
  | nil => rfl
  | cons p ps =>
    unfold badPairF at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    unfold badPair
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨b1, b2⟩ := inBox_iff.1 h5 q hq
    simp only [Bool.and_eq_true, Nat.ble_eq]
    refine ⟨⟨b1, b2⟩, ?_⟩
    unfold beats
    rw [allBelow_iff] at h6 ⊢
    intro n hn
    have := h6 n hn
    simp only [Bool.or_eq_true, List.all_eq_true, Nat.blt_eq] at this ⊢
    rcases this with h | h
    · refine lt_of_lt_of_le (Nat.add_lt_add_right h _) ?_
      have g1 : leastOf (·.x) p ps ≤ q.x := le_leastOf P.x p ps q hq
      have g2 : leastOf (·.y) p ps ≤ q.y := le_leastOf P.y p ps q hq
      have g3 : leastOf (fun p => H - p.x) p ps ≤ H - q.x := le_leastOf (fun p : P => H - p.x) p ps q hq
      have g4 : leastOf (fun p => H - p.y) p ps ≤ H - q.y := le_leastOf (fun p : P => H - p.y) p ps q hq
      replace g1 := (Nat.sub_add_cancel h1).le.trans g1
      replace g2 := (Nat.sub_add_cancel h2).le.trans g2
      replace g3 := (Nat.sub_add_cancel h3).le.trans g3
      replace g4 := (Nat.sub_add_cancel h4).le.trans g4
      have key : ∀ a b u v x y : ℕ, u - r + r ≤ x → v - r + r ≤ y →
          a * (u - r) + b * (v - r) + (a + b) * r ≤ a * x + b * y := by
        intro a b u v x y hu hv
        have k1 := Nat.mul_le_mul_left a hu
        have k2 := Nat.mul_le_mul_left b hv
        rw [Nat.mul_add] at k1 k2
        rw [Nat.add_mul]
        omega
      unfold Dir.low Dir.dot
      split
      · exact key _ _ _ _ _ _ g1 g2
      · exact key _ _ _ _ _ _ g3 g2
      · exact key _ _ _ _ _ _ g3 g4
      · exact key _ _ _ _ _ _ g1 g4
    · exact h q hq

theorem getD_zipWith (f : ℕ → ℕ → ℕ) (xs ys : Array ℕ) {i : ℕ} (hx : i < xs.size)
    (hy : i < ys.size) : (Array.zipWith f xs ys).getD i 0 = f (xs.getD i 0) (ys.getD i 0) := by
  simp [Array.getD, hx, hy]

/-- Raising some entries of an array: no entry falls, and those entries are high enough. -/
theorem raise_ge (g : ℕ → ℕ) (a : ℕ) (is : List ℕ) : ∀ (l : Array ℕ),
    (is.foldl (fun l i => l.modify (4 * a + i) fun v => Nat.max v (g (4 * a + i))) l).size = l.size ∧
    (∀ n, l.getD n 0 ≤
      (is.foldl (fun l i => l.modify (4 * a + i) fun v => Nat.max v (g (4 * a + i))) l).getD n 0) ∧
    ∀ i ∈ is, 4 * a + i < l.size → g (4 * a + i) ≤
      (is.foldl (fun l i => l.modify (4 * a + i) fun v => Nat.max v (g (4 * a + i))) l).getD (4 * a + i) 0 := by
  have one : ∀ (l : Array ℕ) (m n w : ℕ), (l.modify m fun v => Nat.max v w).getD n 0 =
      if m = n ∧ n < l.size then Nat.max (l.getD n 0) w else l.getD n 0 := by
    intro l m n w
    by_cases hn : n < l.size
    · by_cases hm : m = n <;> simp [Array.getD, hn, Array.getElem_modify, hm]
    · simp [Array.getD, hn]
  induction is with
  | nil => intro l; exact ⟨rfl, fun _ => le_rfl, fun i hi => by simp at hi⟩
  | cons j is ih =>
    intro l
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (l.modify (4 * a + j) fun v => Nat.max v (g (4 * a + j)))
    rw [Array.size_modify] at h1 h3
    refine ⟨h1, fun n => le_trans ?_ (h2 n), fun i hi hlt => ?_⟩
    · rw [one]
      split_ifs
      · exact Nat.le_max_left _ _
      · exact le_rfl
    · rcases List.mem_cons.1 hi with rfl | hi
      · refine le_trans ?_ (h2 _)
        rw [one, ite_eq_left ⟨rfl, hlt⟩]
        exact Nat.le_max_right _ _
      · exact h3 i hi hlt

section

variable {e : Env} (h : EnvOK e)
include h

theorem EnvOK.bin (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    ∃ a, a < e.geo.K ∧ InBinA e.geo a θ :=
  h.geo.cover _ _ (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩)
    (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))
    (by have := Real.cos_sq_add_sin_sq θ; linarith)

/-- Reaches of a cell bound its centres. The corners must have no coordinate above `H`; the
subtraction in `Dir.dot` only rounds up otherwise. -/
theorem EnvOK.reach_ge {c : Cell} {z : ℝ × ℝ} (hz : z ∈ c.set) :
    (reaches e c).isEmpty = false ∧ ∀ n, n < 4 * (e.geo.K + 1) →
      (e.dir n).dotR z ≤ ((reaches e c).getD n 0 : ℕ) := by
  have up : ∀ (d : Dir) (p : P), d.dotR p.toR ≤ d.dot p := by
    intro d p
    have hsub : ∀ k : ℕ, (H : ℝ) - k ≤ ((H - k : ℕ) : ℝ) := by
      intro k
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : H ≤ H - k + k)
    have hz (k : ℕ) : (if (-(k : ℤ)) < 0 then (k : ℝ) * H else 0) = k * H := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h]
      · rw [ite_eq_left (by omega)]
    have hz' (k : ℕ) : (if ((k : ℤ)) < 0 then (k : ℝ) * H else 0) = 0 := ite_eq_right (by omega)
    have a1 := mul_le_mul_of_nonneg_left (hsub p.x) (Nat.cast_nonneg (α := ℝ) d.ax)
    have a2 := mul_le_mul_of_nonneg_left (hsub p.y) (Nat.cast_nonneg (α := ℝ) d.ay)
    unfold Dir.dotR Dir.shift Dir.vec Dir.dot P.toR
    split <;> simp only [hz, hz'] <;> push_cast <;> linarith
  obtain ⟨pts, r⟩ := c
  cases pts with
  | nil => exact absurd hz (near_nil _ _)
  | cons p ps =>
    constructor
    · have : (reaches e ⟨p :: ps, r⟩).size = e.dirs.size := by simp [reaches]
      rw [Bool.eq_false_iff]
      intro hem
      rw [Array.isEmpty_iff_size_eq_zero, this, h.dirs] at hem
      omega
    · intro n hn
      have hget : (reaches e ⟨p :: ps, r⟩).getD n 0 =
          ps.foldl (fun m p => Nat.max m ((e.dir n).dot p)) ((e.dir n).dot p) +
            ((e.dir n).ax + (e.dir n).ay) * r := by
        unfold reaches
        rw [getD_map' _ e.dirs n default 0 (by rw [h.dirs]; exact hn), top_eq]
        rfl
      rw [hget]
      obtain ⟨hmax, -⟩ := foldl_max (fun p => (e.dir n).dot p) ps p
      have := near_le (a := ((e.dir n).vec.1 : ℝ)) (b := ((e.dir n).vec.2 : ℝ))
        (M := ((ps.foldl (fun m p => Nat.max m ((e.dir n).dot p)) ((e.dir n).dot p) : ℕ) : ℝ)
          - (e.dir n).shift)
        (fun x hx => by
          have h1 := up (e.dir n) x
          have h2 : (((e.dir n).dot x : ℕ) : ℝ) ≤
            ((ps.foldl (fun m p => Nat.max m ((e.dir n).dot p)) ((e.dir n).dot p) : ℕ) : ℝ) := by
            exact_mod_cast hmax x hx
          simp only [Dir.dotR, P.toR] at h1
          linarith) hz
      rw [Dir.abs_vec] at this
      push_cast
      simp only [Dir.dotR]
      dsimp only at this
      linarith

omit h in
theorem beats_sound {lim : Array ℕ} {r : ℕ} {ps : List P} {z : ℝ × ℝ}
    (hb : ∀ p ∈ ps, p.x ≤ H ∧ p.y ≤ H ∧ beats e lim r p = true) (hz : z ∈ Near ps r) {n : ℕ}
    (hn : n < e.dirs.size) : ((lim.getD n 0 : ℕ) : ℝ) < (e.dir n).dotR z := by
  have := near_lt (a := -((e.dir n).vec.1 : ℝ)) (b := -((e.dir n).vec.2 : ℝ))
    (M := (e.dir n).shift - (lim.getD n 0 + ((e.dir n).ax + (e.dir n).ay) * r))
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hb p hp
      have h4 := allBelow_iff.1 h3 n hn
      dsimp only at h4
      rw [Nat.blt_eq] at h4
      have h5 : ((lim.getD n 0 + ((e.dir n).ax + (e.dir n).ay) * r : ℕ) : ℝ) < (e.dir n).dot p := by
        exact_mod_cast h4
      rw [Dir.dot_eq _ h1 h2] at h5
      push_cast at h5
      simp only [Dir.dotR, P.toR] at h5
      linarith) hz
  rw [abs_neg, abs_neg, Dir.abs_vec] at this
  simp only [Dir.dotR]
  linarith

theorem EnvOK.phi_ge (M : Array (Array ℕ)) (hsize : ∀ b, (M.getD b #[]).isEmpty = false →
      (M.getD b #[]).size = e.dirs.size) (hsup : ∀ b, b < e.geo.K → (e.sup.getD b #[]).size = e.dirs.size)
    {n : ℕ} (hn : n < e.dirs.size) : ∀ B, B ≤ e.geo.K → (phiUpTo e M B).size = e.dirs.size ∧
      ∀ b, b < B → (M.getD b #[]).isEmpty = false →
        (M.getD b #[]).getD n 0 - (e.sup.getD b #[]).getD n 0 ≤ (phiUpTo e M B).getD n 0 := by
  intro B
  induction B with
  | zero => intro _; exact ⟨by simp [phiUpTo], fun b hb => absurd hb (Nat.not_lt_zero _)⟩
  | succ B ih =>
    intro hB
    obtain ⟨i1, i2⟩ := ih (by omega)
    unfold phiUpTo
    dsimp only
    split_ifs with hem
    · refine ⟨i1, fun b hb hne => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | rfl
      · exact i2 b h hne
      · rw [hem] at hne; cases hne
    · have hem' : (M.getD B #[]).isEmpty = false := by simpa using hem
      have s1 := hsize B hem'
      have s2 := hsup B (by omega)
      have s3 : (Array.zipWith (fun r s => r - s) (M.getD B #[]) (e.sup.getD B #[])).size =
          e.dirs.size := by rw [Array.size_zipWith, s1, s2, Nat.min_self]
      refine ⟨by rw [Array.size_zipWith, i1, s3, Nat.min_self], fun b hb hne => ?_⟩
      rw [getD_zipWith (fun m v => Nat.max m v) _ _ (i1.symm ▸ hn) (s3.symm ▸ hn),
        getD_zipWith (fun r s => r - s) _ _ (s1.symm ▸ hn) (s2.symm ▸ hn)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | rfl
      · exact (i2 b h hne).trans (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _

theorem EnvOK.limits_ge (M : Array (Array ℕ)) (hsize : ∀ b, (M.getD b #[]).isEmpty = false →
      (M.getD b #[]).size = e.dirs.size) {a b : ℕ} (ha : a < e.geo.K) (hb : b < e.geo.K)
    (hM : (M.getD b #[]).isEmpty = false) (q : Fin 4) :
    (∀ k, k = a ∨ k = a + 1 → (M.getD b #[]).getD (4 * k + q) 0 ≤
      (limits e (ownOf e M) (phiOf e M) a).getD (4 * k + q) 0 +
        (e.kap.getD a 0 * (e.dir (4 * k + q)).R + (e.sup.getD b #[]).getD (4 * k + q) 0)) ∧
    (∀ k, k = b ∨ k = b + 1 → (M.getD b #[]).getD (4 * k + q) 0 ≤
      (limits e (ownOf e M) (phiOf e M) a).getD (4 * k + q) 0 +
        (e.kap.getD b 0 * (e.dir (4 * k + q)).R + (e.sup.getD a #[]).getD (4 * k + q) 0)) := by
  have hq := q.isLt
  have hown : (ownOf e M).size = e.dirs.size := by simp [ownOf]
  have hz : (Array.zipWith (fun v s => v - s) (ownOf e M) (e.sup.getD a #[])).size = e.dirs.size := by
    rw [Array.size_zipWith, hown, h.supSize a ha, Nat.min_self]
  obtain ⟨-, r2, r3⟩ := raise_ge (fun n => (phiOf e M).getD n 0 - e.kap.getD a 0 * (e.dir n).R) a
    (List.range 8) (Array.zipWith (fun v s => v - s) (ownOf e M) (e.sup.getD a #[]))
  rw [hz] at r3
  constructor
  · intro k hk
    have hn : 4 * k + (q : ℕ) < e.dirs.size := by rw [h.dirs]; omega
    have hphi := (h.phi_ge M hsize h.supSize hn e.geo.K le_rfl).2 b hb hM
    obtain ⟨i, hi, hki⟩ : ∃ i, i < 8 ∧ 4 * k + (q : ℕ) = 4 * a + i := by
      rcases hk with rfl | rfl
      · exact ⟨q, by omega, rfl⟩
      · exact ⟨4 + q, by omega, by omega⟩
    have := r3 i (List.mem_range.2 hi) (by rw [← hki]; exact hn)
    rw [← hki] at this
    change _ ≤ (phiOf e M).getD _ 0 at hphi
    change _ ≤ (limits e (ownOf e M) (phiOf e M) a).getD _ 0 at this
    omega
  · intro k hk
    have hn : 4 * k + (q : ℕ) < e.dirs.size := by rw [h.dirs]; omega
    have h1 := r2 (4 * k + q)
    change _ ≤ (limits e (ownOf e M) (phiOf e M) a).getD _ 0 at h1
    rw [getD_zipWith _ _ _ (by rw [hown]; exact hn) (by rw [h.supSize a ha]; exact hn)] at h1
    have h2 : (M.getD b #[]).getD (4 * k + q) 0 - e.kap.getD b 0 * (e.dir (4 * k + q)).R ≤
        (ownOf e M).getD (4 * k + q) 0 := by
      have hw : ownLim e M b (4 * k + q) =
          (M.getD b #[]).getD (4 * k + q) 0 - e.kap.getD b 0 * (e.dir (4 * k + q)).R := by
        unfold ownLim
        dsimp only
        rw [hM]
        simp
      rw [← hw]
      unfold ownOf
      rw [getD_map_range _ _ _ _ hn]
      have d1 : (4 * k + (q : ℕ)) / 4 = k := by omega
      dsimp only
      rw [d1]
      have hr : ∀ x y : ℕ, y ≤ Nat.max x y := fun x y => Nat.le_max_right x y
      have hl : ∀ x y : ℕ, x ≤ Nat.max x y := fun x y => Nat.le_max_left x y
      rcases hk with rfl | rfl
      · rw [ite_eq_left hb]
        split_ifs
        · exact hl _ _
        · exact le_rfl
      · rw [ite_eq_left (Nat.succ_pos b), Nat.add_sub_cancel]
        exact hr _ _
    omega

/-- A cell that passes `badPair` holds no centre of a square that avoids the source. -/
theorem EnvOK.badPair_sound {src : Tile} {a : ℕ} (ha : a < e.geo.K) {ci cj : ℝ × ℝ} {θi θj : ℝ}
    (hdis : Disjoint (Sq26.openSquare ci θi) (Sq26.openSquare cj θj)) (hi : InBinA e.geo a θi)
    {b : ℕ} (hb : b < e.geo.K) (hbj : InBinA e.geo b θj) (hzj : lat cj ∈ (src.getD b noCell).set)
    (c : Cell)
    (hc : badPair e (limits e (ownOf e (src.map (reaches e))) (phiOf e (src.map (reaches e))) a) c = true) :
    lat ci ∉ c.set := by
  intro hz
  obtain ⟨hne, hreach⟩ := h.reach_ge hzj
  set M := src.map (reaches e) with hM
  have hMb : M.getD b #[] = reaches e (src.getD b noCell) :=
    getD_map' _ _ _ _ _ (lt_size_of_mem hzj)
  have hne' : (M.getD b #[]).isEmpty = false := by rw [hMb]; exact hne
  have hsize : ∀ b, (M.getD b #[]).isEmpty = false → (M.getD b #[]).size = e.dirs.size := by
    intro b hb
    by_cases hlt : b < src.size
    · rw [hM, getD_map' _ _ _ noCell _ hlt] at hb ⊢
      unfold reaches at hb ⊢
      split at hb
      · simp at hb
      · simp
    · have : M.getD b #[] = #[] := by simp [hM, Array.getD, hlt]
      rw [this] at hb
      simp at hb
  have hbeat : ∀ n, n < 4 * (e.geo.K + 1) →
      (((limits e (ownOf e M) (phiOf e M) a).getD n 0 : ℕ) : ℝ) < (e.dir n).dotR (lat ci) := by
    intro n hn
    refine beats_sound (ps := c.pts) (r := c.r) ?_ hz (by rw [h.dirs]; exact hn)
    intro p hp
    have := (List.all_eq_true.1 hc) p hp
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hS : (0 : ℝ) < S := by norm_num [S]
  -- `D` below the limit, for the grid direction `n`
  have step : ∀ n, n < 4 * (e.geo.K + 1) → ∀ w : ℕ,
      (M.getD b #[]).getD n 0 ≤ (limits e (ownOf e M) (phiOf e M) a).getD n 0 + w →
      dt (castV (e.dir n).vec) (lat cj - lat ci) < (w : ℝ) := by
    intro n hn w hw
    have h2 := hbeat n hn
    have h3 := hreach n hn
    rw [← hMb] at h3
    have h4 : (((M.getD b #[]).getD n 0 : ℕ) : ℝ) ≤
        ((limits e (ownOf e M) (phiOf e M) a).getD n 0 : ℕ) + (w : ℝ) := by exact_mod_cast hw
    simp only [Dir.dotR] at h2 h3
    simp only [dt, castV, Prod.fst_sub, Prod.snd_sub]
    linarith
  have scale : ∀ f : ℝ × ℝ, dt f (lat cj - lat ci) = S * dt f (cj - ci) := by
    intro f; simp only [dt, lat, Prod.fst_sub, Prod.snd_sub]; ring
  refine overlap (c1 := ci) (c2 := cj) (θ1 := θi) (θ2 := θj) ?_ ?_ hdis
  · intro q
    have hq := q.isLt
    have := h.not_separated ha hb hi hbj q (lat cj - lat ci) (fun k hk =>
      step _ (by omega) _ ((h.limits_ge M hsize ha hb hne' q).1 k hk))
    rw [scale] at this
    exact lt_of_mul_lt_mul_left this hS.le
  · intro q
    have hq := q.isLt
    have := h.not_separated hb ha hbj hi q (lat cj - lat ci) (fun k hk =>
      step _ (by omega) _ ((h.limits_ge M hsize ha hb hne' q).2 k hk))
    rw [scale] at this
    exact lt_of_mul_lt_mul_left this hS.le

end

end

end Marks
