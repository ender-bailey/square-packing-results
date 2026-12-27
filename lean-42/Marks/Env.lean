import Marks.Cut
import Marks.Overlap

/-! What the tables in `Env` mean. -/

namespace Marks

open SqCheck

noncomputable section

/-- `f (cos t, sin t)` for the side direction `q` of a square whose angle lies between two grid
directions. -/
structure InArc (ua ub : ℤ × ℤ) (ra rb : ℤ) (θ α β : ℝ) : Prop where
  a0 : 0 ≤ α
  b0 : 0 ≤ β
  one : 1 ≤ α + β
  c : Real.cos θ = α * ((ua.1 : ℝ) / ra) + β * ((ub.1 : ℝ) / rb)
  s : Real.sin θ = α * ((ua.2 : ℝ) / ra) + β * ((ub.2 : ℝ) / rb)

def castV (v : ℤ × ℤ) : ℝ × ℝ := (v.1, v.2)

theorem InArc.side {ua ub : ℤ × ℤ} {ra rb : ℤ} {θ α β : ℝ} (h : InArc ua ub ra rb θ α β)
    (q : Fin 4) (x : ℝ × ℝ) : dt (side q θ) x =
      α * (dt (castV (rot q ua)) x / ra) + β * (dt (castV (rot q ub)) x / rb) := by
  fin_cases q <;> simp only [Marks.side, rot, dt, castV, h.c, h.s] <;> push_cast <;> ring

theorem idot_cast (u v : ℤ × ℤ) : ((idot u v : ℤ) : ℝ) = dt (castV u) (castV v) := by
  simp [idot, dt, castV]

theorem dt_comm (u v : ℝ × ℝ) : dt u v = dt v u := by simp only [dt]; ring

/-- `|x| + |y| >= 1` on the unit circle. -/
theorem one_le_abs_add {x y : ℝ} (h : x * x + y * y = 1) : 1 ≤ |x| + |y| := by
  have h1 := abs_mul_abs_self x
  have h2 := abs_mul_abs_self y
  have h3 := abs_nonneg x
  have h4 := abs_nonneg y
  nlinarith [mul_nonneg h3 h4]

/-- The bound on `p + q` behind `kapOk`. -/
theorem kap_bound {ua ub : ℤ × ℤ} {ra rb : ℤ} (hra : 0 < ra) (hrb : 0 < rb)
    (na : ua.1 * ua.1 + ua.2 * ua.2 = ra * ra) (nb : ub.1 * ub.1 + ub.2 * ub.2 = rb * rb)
    {θ α β : ℝ} (h : InArc ua ub ra rb θ α β) {k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s)
    (hok : 8 * (k * k) * (ra * rb) ≤ s * s * (ra * rb + (ua.1 * ub.1 + ua.2 * ub.2))) :
    (α + β) * k ≤ s / 2 := by
  have hra' : (0 : ℝ) < ra := by exact_mod_cast hra
  have hrb' : (0 : ℝ) < rb := by exact_mod_cast hrb
  have na' : (ua.1 : ℝ) * ua.1 + ua.2 * ua.2 = ra * ra := by exact_mod_cast na
  have nb' : (ub.1 : ℝ) * ub.1 + ub.2 * ub.2 = rb * rb := by exact_mod_cast nb
  set g : ℝ := (ua.1 * ub.1 + ua.2 * ub.2) / (ra * rb) with hg
  have hgm : g * (ra * rb) = ua.1 * ub.1 + ua.2 * ub.2 := div_mul_cancel₀ _ (by positivity)
  have hok' : 8 * (k * k) ≤ s * s * (1 + g) := by
    have hpos : (0 : ℝ) < ra * rb := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    calc 8 * (k * k) * (ra * rb) ≤ _ := hok
      _ = s * s * (1 + g) * (ra * rb) := by rw [← hgm]; ring
  have hunit : α * α + β * β + 2 * (α * β) * g = 1 := by
    have h1 := Real.cos_sq_add_sin_sq θ
    rw [h.c, h.s] at h1
    have ea : ((ua.1 : ℝ) / ra) * (ua.1 / ra) + (ua.2 / ra) * (ua.2 / ra) = 1 := by
      field_simp; linarith
    have eb : ((ub.1 : ℝ) / rb) * (ub.1 / rb) + (ub.2 / rb) * (ub.2 / rb) = 1 := by
      field_simp; linarith
    have eg : ((ua.1 : ℝ) / ra) * (ub.1 / rb) + (ua.2 / ra) * (ub.2 / rb) = g := by
      rw [hg]; field_simp
    linear_combination h1 - α ^ 2 * ea - β ^ 2 * eb - 2 * α * β * eg
  have hab := mul_nonneg h.a0 h.b0
  have hg1 : g ≤ 1 := by
    -- Cauchy-Schwarz
    have e : (ua.1 * ub.1 + ua.2 * ub.2 : ℝ) ≤ ra * rb := by
      have hsq : (ua.1 * ub.1 + ua.2 * ub.2 : ℝ) ^ 2 ≤ (ra * rb : ℝ) ^ 2 := by
        have : (ra * rb : ℝ) ^ 2 = (ua.1 * ua.1 + ua.2 * ua.2) * (ub.1 * ub.1 + ub.2 * ub.2) := by
          rw [na', nb']; ring
        rw [this]
        nlinarith [sq_nonneg ((ua.1 : ℝ) * ub.2 - ua.2 * ub.1)]
      exact le_of_sq_le_sq hsq (by positivity) 
    rw [hg]; exact (div_le_one (by positivity)).2 e
  -- (α+β)² (1+g)/2 ≤ 1
  have h2 : (α + β) ^ 2 * (1 + g) ≤ 2 := by nlinarith [sq_nonneg (α - β)]
  have h3 : ((α + β) * k) ^ 2 ≤ (s / 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hok' (sq_nonneg (α + β))
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs hs)
    nlinarith
  exact le_of_sq_le_sq h3 (by linarith)

theorem cauchy {ua ub : ℤ × ℤ} {ra rb : ℤ} (hra : 0 < ra) (hrb : 0 < rb)
    (na : ua.1 * ua.1 + ua.2 * ua.2 = ra * ra) (nb : ub.1 * ub.1 + ub.2 * ub.2 = rb * rb) :
    ua.1 * ub.1 + ua.2 * ub.2 ≤ ra * rb := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have : (ra * rb) ^ 2 = (ua.1 * ua.1 + ua.2 * ua.2) * (ub.1 * ub.1 + ub.2 * ub.2) := by
    rw [na, nb]; ring
  rw [this]
  nlinarith [sq_nonneg (ua.1 * ub.2 - ua.2 * ub.1)]

/-- What `mkEnv` checks. -/
structure EnvOK (e : Env) : Prop where
  geo : GeoOK e.geo
  L_n : 0 < e.L.n
  L_d : 0 < e.L.d
  seats : 0 < e.seats
  rho_n : 0 < e.rho.n
  rho_d : 0 < e.rho.d
  marks : ∀ i, i < e.marks.size → 0 < (e.marks.getD i default).d
  dirs : e.dirs.size = 4 * (e.geo.K + 1)
  dir : ∀ n, n < 4 * (e.geo.K + 1) → e.dir n = mkDir e.geo n
  kap : ∀ a, a < e.geo.K → kapOk e.geo a (e.kap.getD a 0) = true
  sup : ∀ a, a < e.geo.K → ∀ n, n < 4 * (e.geo.K + 1) →
    (e.sup.getD a #[]).getD n 0 = supOf e.geo (e.kap.getD a 0) a n (e.dir n)
  supSize : ∀ a, a < e.geo.K → (e.sup.getD a #[]).size = e.dirs.size
  aligned : ∀ a, a < e.geo.K → ∀ b, b < e.geo.K → aligned e.geo a b = true
  dep : ∀ a, a < e.geo.K →
    depOk e.geo (e.kap.getD a 0) (chordLen e.L e.seats) a (e.dep.getD a 0) = true
  len : chordLen e.L e.seats ≤ S
  len2 : S ≤ 2 * chordLen e.L e.seats
  wall : ∀ a, a < e.geo.K → nonneg (wallBox e.L e.geo a) = true

section

variable {e : Env} (h : EnvOK e)
include h

abbrev Env.U (e : Env) (k : ℕ) : ℤ × ℤ := e.geo.U.getD k (1, 0)
abbrev Env.R (e : Env) (k : ℕ) : ℤ := e.geo.R.getD k 1

theorem EnvOK.dir_eq {k : ℕ} (hk : k ≤ e.geo.K) (q : Fin 4) :
    (e.dir (4 * k + q)).vec = rot q (e.U k) ∧ ((e.dir (4 * k + q)).R : ℤ) = e.R k := by
  obtain ⟨h1, h2⟩ := h.geo.U_nonneg k hk
  have h3 := h.geo.R_pos k hk
  have hq := q.isLt
  have d1 : (4 * k + (q : ℕ)) / 4 = k := by omega
  have d2 : (4 * k + (q : ℕ)) % 4 = q := by omega
  rw [h.dir _ (by omega)]
  unfold mkDir
  rw [d1, d2]
  refine ⟨?_, Int.toNat_of_nonneg h3.le⟩
  unfold Env.U
  generalize e.geo.U.getD k (1, 0) = u at h1 h2 ⊢
  obtain ⟨c, s⟩ := u
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le h2
  fin_cases q <;> simp [Dir.vec, rot]

/-- An angle in bin `a`, with its two weights. -/
theorem EnvOK.arc {a : ℕ} {θ : ℝ} (hbin : InBinA e.geo a θ) :
    ∃ α β, InArc (e.U a) (e.U (a + 1)) (e.R a) (e.R (a + 1)) θ α β := by
  obtain ⟨α, β, h1, h2, h3, h4, h5⟩ := hbin
  exact ⟨α, β, h1, h2, h3, h4, h5⟩

theorem EnvOK.kap_bound {a : ℕ} (ha : a < e.geo.K) {θ α β : ℝ}
    (hθ : InArc (e.U a) (e.U (a + 1)) (e.R a) (e.R (a + 1)) θ α β) :
    (α + β) * (e.kap.getD a 0 : ℕ) ≤ (S : ℝ) / 2 := by
  have hk := h.kap a ha
  simp only [kapOk, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact Marks.kap_bound (h.geo.R_pos a ha.le) (h.geo.R_pos (a + 1) ha) (h.geo.U_norm a ha.le)
    (h.geo.U_norm (a + 1) ha) hθ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hk.2)

theorem EnvOK.kap_half {a : ℕ} (ha : a < e.geo.K) : 2 * e.kap.getD a 0 ≤ S := by
  have hk := h.kap a ha
  simp only [kapOk, Bool.and_eq_true, decide_eq_true_eq] at hk
  have h1 := h.geo.R_pos a ha.le
  have h2 := h.geo.R_pos (a + 1) ha
  have hc := cauchy h1 h2 (h.geo.U_norm a ha.le) (h.geo.U_norm (a + 1) ha)
  have hw : 0 < e.geo.R.getD a 1 * e.geo.R.getD (a + 1) 1 := mul_pos h1 h2
  have h3 : 8 * ((e.kap.getD a 0 : ℤ) * (e.kap.getD a 0 : ℤ)) ≤ (S : ℤ) * S * 2 := by
    refine le_of_mul_le_mul_right (hk.2.trans ?_) hw
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℤ) ≤ (S : ℤ) * S)
    linarith
  have h4 : ((2 * e.kap.getD a 0 : ℕ) : ℤ) ^ 2 ≤ ((S : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
  exact_mod_cast le_of_sq_le_sq h4 (by positivity)

omit h in
theorem wide_rot (q : ℕ) (d u : ℤ × ℤ) : wide (rot q d) u = wide d u := by
  have h4 : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
  unfold wide idot
  rcases h4 with h | h | h | h
  · simp [rot, h]
  · have e1 : (rot q d).1 * u.1 + (rot q d).2 * u.2 =
        -(d.1 * (rot 1 u).1 + d.2 * (rot 1 u).2) := by simp [rot, h] <;> ring
    have e2 : (rot q d).1 * (rot 1 u).1 + (rot q d).2 * (rot 1 u).2 = d.1 * u.1 + d.2 * u.2 := by
      simp [rot, h] <;> ring
    rw [e1, e2, Int.natAbs_neg, add_comm]
  · have e1 : (rot q d).1 * u.1 + (rot q d).2 * u.2 = -(d.1 * u.1 + d.2 * u.2) := by
      simp [rot, h] <;> ring
    have e2 : (rot q d).1 * (rot 1 u).1 + (rot q d).2 * (rot 1 u).2 =
        -(d.1 * (rot 1 u).1 + d.2 * (rot 1 u).2) := by simp [rot, h] <;> ring
    rw [e1, e2, Int.natAbs_neg, Int.natAbs_neg]
  · have e1 : (rot q d).1 * u.1 + (rot q d).2 * u.2 =
        d.1 * (rot 1 u).1 + d.2 * (rot 1 u).2 := by simp [rot, h] <;> ring
    have e2 : (rot q d).1 * (rot 1 u).1 + (rot q d).2 * (rot 1 u).2 =
        -(d.1 * u.1 + d.2 * u.2) := by simp [rot, h] <;> ring
    rw [e1, e2, Int.natAbs_neg, add_comm]

/-- Two unit directions: `|cos| + |sin| >= 1`. -/
theorem EnvOK.wide_ge {k j : ℕ} (hk : k ≤ e.geo.K) (hj : j ≤ e.geo.K) :
    e.R k * e.R j ≤ (wide (e.U k) (e.U j) : ℤ) := by
  have n1 := h.geo.U_norm k hk
  have n2 := h.geo.U_norm j hj
  have r1 := h.geo.R_pos k hk
  have r2 := h.geo.R_pos j hj
  unfold wide
  push_cast
  refine le_of_sq_le_sq ?_ (by positivity)
  set x := idot (e.U k) (e.U j) with hx
  set y := idot (e.U k) (rot 1 (e.U j)) with hy
  have hxy : (e.R k * e.R j) ^ 2 = x * x + y * y := by
    have : (e.R k * e.R j) ^ 2 = (e.R k * e.R k) * (e.R j * e.R j) := by ring
    rw [this, ← n1, ← n2, hx, hy]
    simp only [idot, rot]
    ring
  rw [hxy, ← abs_mul_abs_self x, ← abs_mul_abs_self y]
  nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]

/-- Every entry of `sup` is at most the half width at both ends of its bin. -/
theorem EnvOK.sup_le {t : ℕ} (ht : t < e.geo.K) {k : ℕ} (hk : k ≤ e.geo.K) (q : Fin 4) {j : ℕ}
    (hj : j = t ∨ j = t + 1) :
    (((e.sup.getD t #[]).getD (4 * k + q) 0 : ℕ) : ℝ) / (e.R k : ℝ) ≤
      S * ((wide (e.U k) (e.U j) : ℕ) : ℝ) / (2 * ((e.R k : ℝ) * e.R j)) := by
  have hq := q.isLt
  have hj' : j ≤ e.geo.K := by omega
  have r1 : (0 : ℝ) < e.R k := by exact_mod_cast h.geo.R_pos k hk
  have r2 : (0 : ℝ) < e.R j := by exact_mod_cast h.geo.R_pos j hj'
  obtain ⟨dv, dR⟩ := h.dir_eq hk q
  have dR' : ((e.dir (4 * k + q)).R : ℝ) = e.R k := by exact_mod_cast dR
  rw [h.sup t ht _ (by omega)]
  unfold supOf
  split_ifs with hc
  · push_cast
    rw [dR', mul_div_assoc, div_self r1.ne', mul_one, le_div_iff₀ (by positivity)]
    have h1 : (2 : ℝ) * (e.kap.getD t 0 : ℕ) ≤ S := by exact_mod_cast h.kap_half ht
    have h2 : (e.R k : ℝ) * e.R j ≤ (wide (e.U k) (e.U j) : ℕ) := by
      exact_mod_cast h.wide_ge hk hj'
    calc ((e.kap.getD t 0 : ℕ) : ℝ) * (2 * ((e.R k : ℝ) * e.R j))
        = (2 * (e.kap.getD t 0 : ℕ)) * ((e.R k : ℝ) * e.R j) := by ring
      _ ≤ S * (wide (e.U k) (e.U j) : ℕ) := mul_le_mul h1 h2 (by positivity) (by positivity)
  · have h1 : ∀ m, m = S * wide (e.dir (4 * k + q)).vec (e.U j) / (2 * (e.R j).toNat) →
        (m : ℝ) / (e.R k : ℝ) ≤ S * ((wide (e.U k) (e.U j) : ℕ) : ℝ) / (2 * ((e.R k : ℝ) * e.R j)) := by
      intro m hm
      rw [dv, wide_rot] at hm
      have hRj : (((e.R j).toNat : ℕ) : ℝ) = e.R j := by
        have := Int.toNat_of_nonneg (h.geo.R_pos j hj').le
        exact_mod_cast this
      have h2 : (m : ℝ) ≤ (S * (wide (e.U k) (e.U j) : ℕ) : ℝ) / (2 * e.R j) := by
        rw [hm]
        refine Nat.cast_div_le.trans ?_
        push_cast
        rw [hRj]
      rw [div_le_iff₀ r1]
      refine h2.trans (le_of_eq ?_)
      field_simp
    refine le_trans ?_ (h1 _ rfl)
    rw [div_le_div_iff_of_pos_right r1]
    dsimp only
    rcases hj with rfl | rfl
    · exact_mod_cast Nat.min_le_left _ _
    · exact_mod_cast Nat.min_le_right _ _

omit h in
theorem abs_sum_same {a b c d x y z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0 ∧ w ≤ 0)) :
    |a * x + b * y + c * z + d * w| = a * |x| + b * |y| + c * |z| + d * |w| := by
  rcases hs with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonneg h4,
      abs_of_nonneg (by positivity)]
  · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos h3, abs_of_nonpos h4, abs_of_nonpos]
    · ring
    · have := mul_nonneg ha (neg_nonneg.2 h1)
      have := mul_nonneg hb (neg_nonneg.2 h2)
      have := mul_nonneg hc (neg_nonneg.2 h3)
      have := mul_nonneg hd (neg_nonneg.2 h4)
      linarith

omit h in
theorem sameSign_iff {a b c d : ℤ} (hs : sameSign a b c d = true) :
    (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0 ∧ d ≤ 0) := by
  simp only [sameSign, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  tauto

omit h in
theorem hw_side (θ φ : ℝ) (q : Fin 4) : hw θ (side q φ) = hw θ (side 0 φ) := by
  have a1 : dt (side 0 θ) (side 1 φ) = -dt (side 1 θ) (side 0 φ) := by simp only [dt, side]; ring
  have a2 : dt (side 1 θ) (side 1 φ) = dt (side 0 θ) (side 0 φ) := by simp only [dt, side]; ring
  have b1 : dt (side 0 θ) (side 2 φ) = -dt (side 0 θ) (side 0 φ) := by simp only [dt, side]; ring
  have b2 : dt (side 1 θ) (side 2 φ) = -dt (side 1 θ) (side 0 φ) := by simp only [dt, side]; ring
  have c1 : dt (side 0 θ) (side 3 φ) = dt (side 1 θ) (side 0 φ) := by simp only [dt, side]; ring
  have c2 : dt (side 1 θ) (side 3 φ) = -dt (side 0 θ) (side 0 φ) := by simp only [dt, side]; ring
  unfold hw
  fin_cases q
  · rfl
  · show (|dt (side 0 θ) (side 1 φ)| + |dt (side 1 θ) (side 1 φ)|) / 2 = _
    rw [a1, a2, abs_neg, add_comm]
  · show (|dt (side 0 θ) (side 2 φ)| + |dt (side 1 θ) (side 2 φ)|) / 2 = _
    rw [b1, b2, abs_neg, abs_neg]
  · show (|dt (side 0 θ) (side 3 φ)| + |dt (side 1 θ) (side 3 φ)|) / 2 = _
    rw [c1, c2, abs_neg, add_comm]

omit h in
theorem half_le_hw (θ φ : ℝ) (q : Fin 4) : 1 / 2 ≤ hw θ (side q φ) := by
  rw [hw_side]
  have : 1 ≤ |dt (side 0 θ) (side 0 φ)| + |dt (side 1 θ) (side 0 φ)| := by
    apply one_le_abs_add
    have h1 := Real.cos_sq_add_sin_sq θ
    have h2 := Real.cos_sq_add_sin_sq φ
    simp only [dt, side]
    linear_combination (Real.cos φ ^ 2 + Real.sin φ ^ 2) * h1 + h2
  unfold hw
  linarith

/-- The half width of a square of bin `t` along a side direction of bin `o`, from the ends. -/
theorem EnvOK.hw_ge {o t : ℕ} (ho : o < e.geo.K) (ht : t < e.geo.K) (hne : t ≠ o)
    {θ φ α β γ δ : ℝ} (hθ : InArc (e.U o) (e.U (o + 1)) (e.R o) (e.R (o + 1)) θ α β)
    (hφ : InArc (e.U t) (e.U (t + 1)) (e.R t) (e.R (t + 1)) φ γ δ) {s s' : ℝ}
    (h0 : 0 ≤ s) (h0' : 0 ≤ s')
    (h1 : ∀ j, j = t ∨ j = t + 1 →
      s ≤ S * ((wide (e.U o) (e.U j) : ℕ) : ℝ) / (2 * ((e.R o : ℝ) * e.R j)))
    (h2 : ∀ j, j = t ∨ j = t + 1 →
      s' ≤ S * ((wide (e.U (o + 1)) (e.U j) : ℕ) : ℝ) / (2 * ((e.R (o + 1) : ℝ) * e.R j)))
    (q : Fin 4) : α * s + β * s' ≤ S * hw φ (side q θ) := by
  rw [hw_side]
  have r1 : (0 : ℝ) < e.R o := by exact_mod_cast h.geo.R_pos o ho.le
  have r2 : (0 : ℝ) < e.R (o + 1) := by exact_mod_cast h.geo.R_pos (o + 1) ho
  have r3 : (0 : ℝ) < e.R t := by exact_mod_cast h.geo.R_pos t ht.le
  have r4 : (0 : ℝ) < e.R (t + 1) := by exact_mod_cast h.geo.R_pos (t + 1) ht
  have ha := h.aligned t ht o ho
  simp only [Marks.aligned, Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true] at ha
  obtain ⟨s1, s2⟩ := ha
  have key : ∀ m : ℕ, ∀ x1 x2 x3 x4 : ℤ,
      x1 = idot (e.U o) (rot m (e.U t)) → x2 = idot (e.U o) (rot m (e.U (t + 1))) →
      x3 = idot (e.U (o + 1)) (rot m (e.U t)) → x4 = idot (e.U (o + 1)) (rot m (e.U (t + 1))) →
      sameSign x1 x2 x3 x4 = true → ∀ D : ℝ,
      D = α * γ / (e.R o * e.R t) * x1 + α * δ / (e.R o * e.R (t + 1)) * x2 +
          β * γ / (e.R (o + 1) * e.R t) * x3 + β * δ / (e.R (o + 1) * e.R (t + 1)) * x4 →
      |D| = α * γ / (e.R o * e.R t) * (x1.natAbs : ℕ) + α * δ / (e.R o * e.R (t + 1)) * (x2.natAbs : ℕ) +
          β * γ / (e.R (o + 1) * e.R t) * (x3.natAbs : ℕ) +
          β * δ / (e.R (o + 1) * e.R (t + 1)) * (x4.natAbs : ℕ) := by
    intro m x1 x2 x3 x4 _ _ _ _ hs D hD
    have a0 := hθ.a0; have b0 := hθ.b0; have c0 := hφ.a0; have d0 := hφ.b0
    rw [hD, abs_sum_same (by positivity) (by positivity) (by positivity) (by positivity)
      (by rcases sameSign_iff hs with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
          · left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
              by exact_mod_cast h4⟩
          · right; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
              by exact_mod_cast h4⟩)]
    simp only [Nat.cast_natAbs, Int.cast_abs]
  have k0 := key 0 _ _ _ _ rfl rfl rfl rfl s1 (dt (side 0 φ) (side 0 θ)) (by
    simp only [side, dt, hθ.c, hθ.s, hφ.c, hφ.s, idot, rot]
    push_cast
    field_simp
    ring)
  have k1 := key 1 _ _ _ _ rfl rfl rfl rfl s2 (dt (side 1 φ) (side 0 θ)) (by
    simp only [side, dt, hθ.c, hθ.s, hφ.c, hφ.s, idot, rot]
    push_cast
    field_simp
    ring)
  have a0 := hθ.a0; have b0 := hθ.b0; have c0 := hφ.a0; have d0 := hφ.b0
  have e1 := h1 t (Or.inl rfl)
  have e2 := h1 (t + 1) (Or.inr rfl)
  have e3 := h2 t (Or.inl rfl)
  have e4 := h2 (t + 1) (Or.inr rfl)
  have total : (S : ℝ) * hw φ (side 0 θ) =
      α * γ * (S * ((wide (e.U o) (e.U t) : ℕ) : ℝ) / (2 * ((e.R o : ℝ) * e.R t))) +
      α * δ * (S * ((wide (e.U o) (e.U (t + 1)) : ℕ) : ℝ) / (2 * ((e.R o : ℝ) * e.R (t + 1)))) +
      β * γ * (S * ((wide (e.U (o + 1)) (e.U t) : ℕ) : ℝ) / (2 * ((e.R (o + 1) : ℝ) * e.R t))) +
      β * δ * (S * ((wide (e.U (o + 1)) (e.U (t + 1)) : ℕ) : ℝ) /
        (2 * ((e.R (o + 1) : ℝ) * e.R (t + 1)))) := by
    unfold hw
    rw [k0, k1]
    simp only [wide, Nat.cast_add]
    have r0 : ∀ u : ℤ × ℤ, rot 0 u = u := fun u => rfl
    simp only [r0]
    field_simp
    ring
  rw [total]
  have m1 := mul_le_mul_of_nonneg_left e1 (mul_nonneg a0 c0)
  have m2 := mul_le_mul_of_nonneg_left e2 (mul_nonneg a0 d0)
  have m3 := mul_le_mul_of_nonneg_left e3 (mul_nonneg b0 c0)
  have m4 := mul_le_mul_of_nonneg_left e4 (mul_nonneg b0 d0)
  have n1 : α * s ≤ α * s * (γ + δ) := le_mul_of_one_le_right (by positivity) hφ.one
  have n2 : β * s' ≤ β * s' * (γ + δ) := le_mul_of_one_le_right (by positivity) hφ.one
  linarith

/-- The heart of the pair rule. `D` is the way from the centre of one square to that of the
other, in lattice units, `o` the bin of the square that owns side direction `q`, and `t` the bin
of the other square. If `D` stays below the limit at both grid directions, `q` does not separate
the squares. -/
theorem EnvOK.not_separated {o t : ℕ} (ho : o < e.geo.K) (ht : t < e.geo.K) {θ φ : ℝ}
    (hθ : InBinA e.geo o θ) (hφ : InBinA e.geo t φ) (q : Fin 4) (D : ℝ × ℝ)
    (hD : ∀ k, k = o ∨ k = o + 1 → dt (castV (e.dir (4 * k + q)).vec) D <
      ((e.kap.getD o 0 * (e.dir (4 * k + q)).R + (e.sup.getD t #[]).getD (4 * k + q) 0 : ℕ) : ℝ)) :
    dt (side q θ) D < S * (1 / 2 + hw φ (side q θ)) := by
  obtain ⟨α, β, hθ⟩ := h.arc hθ
  obtain ⟨γ, δ, hφ⟩ := h.arc hφ
  have hq := q.isLt
  obtain ⟨v1, w1⟩ := h.dir_eq (k := o) ho.le q
  obtain ⟨v2, w2⟩ := h.dir_eq (k := o + 1) ho q
  have r1 : (0 : ℝ) < e.R o := by exact_mod_cast h.geo.R_pos o ho.le
  have r2 : (0 : ℝ) < e.R (o + 1) := by exact_mod_cast h.geo.R_pos (o + 1) ho
  have w1' : ((e.dir (4 * o + q)).R : ℝ) = e.R o := by exact_mod_cast w1
  have w2' : ((e.dir (4 * (o + 1) + q)).R : ℝ) = e.R (o + 1) := by exact_mod_cast w2
  have d1 := hD o (Or.inl rfl)
  have d2 := hD (o + 1) (Or.inr rfl)
  push_cast at d1 d2
  rw [v1, w1'] at d1
  rw [v2, w2'] at d2
  set κ : ℝ := ((e.kap.getD o 0 : ℕ) : ℝ) with hκ
  set s : ℝ := (((e.sup.getD t #[]).getD (4 * o + q) 0 : ℕ) : ℝ) with hs
  set s' : ℝ := (((e.sup.getD t #[]).getD (4 * (o + 1) + q) 0 : ℕ) : ℝ) with hs'
  have f1 : dt (castV (rot q (e.U o))) D / e.R o < κ + s / e.R o := by
    rw [div_lt_iff₀ r1]
    have : (κ + s / e.R o) * e.R o = κ * e.R o + s := by field_simp
    rw [this]; exact d1
  have f2 : dt (castV (rot q (e.U (o + 1)))) D / e.R (o + 1) < κ + s' / e.R (o + 1) := by
    rw [div_lt_iff₀ r2]
    have : (κ + s' / e.R (o + 1)) * e.R (o + 1) = κ * e.R (o + 1) + s' := by field_simp
    rw [this]; exact d2
  have hsum : α * (dt (castV (rot q (e.U o))) D / e.R o) +
      β * (dt (castV (rot q (e.U (o + 1)))) D / e.R (o + 1)) <
      (α + β) * κ + (α * (s / e.R o) + β * (s' / e.R (o + 1))) := by
    have a0 := hθ.a0; have b0 := hθ.b0; have o0 := hθ.one
    rcases a0.eq_or_lt with h' | h'
    · have hb : 0 < β := by linarith
      have := mul_lt_mul_of_pos_left f2 hb
      rw [← h']; linarith
    · have := mul_lt_mul_of_pos_left f1 h'
      have := mul_le_mul_of_nonneg_left f2.le b0
      linarith
  rw [hθ.side q D]
  refine hsum.trans_le ?_
  have hk := h.kap_bound ho hθ
  rw [mul_add]
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have second : α * (s / e.R o) + β * (s' / e.R (o + 1)) ≤ S * hw φ (side q θ) := by
    by_cases hne : t = o
    · subst hne
      have g1 : s = κ * e.R t := by
        rw [hs, h.sup t ht _ (by omega)]
        unfold supOf
        rw [ite_eq_left (by simp; omega)]
        push_cast; rw [w1']
      have g2 : s' = κ * e.R (t + 1) := by
        rw [hs', h.sup t ht _ (by omega)]
        unfold supOf
        rw [ite_eq_left (by simp; omega)]
        push_cast; rw [w2']
      rw [g1, g2, mul_div_assoc, div_self r1.ne', mul_div_assoc, div_self r2.ne']
      have := mul_le_mul_of_nonneg_left (half_le_hw φ θ q) hS
      linarith
    · exact h.hw_ge ho ht hne hθ hφ (by positivity) (by positivity)
        (fun j hj => h.sup_le ht ho.le q hj) (fun j hj => h.sup_le ht ho q hj) q
  linarith

end

end

end Marks
