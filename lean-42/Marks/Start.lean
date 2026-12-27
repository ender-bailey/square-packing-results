import Marks.Run

/-! The starting cells, what `mkEnv` checks, and the theorem for one accepted tree. -/

namespace Marks

open SqCheck

noncomputable section

theorem S_pos : (0 : ℝ) < S := by norm_num [S]

theorem getD_default_size {α : Type} (xs : Array α) (i : ℕ) (d : α) (h : i < xs.size) :
    xs.getD i d ∈ xs := by
  simp [Array.getD, h]

theorem mkEnv_ok {s : Setup} {e : Env} (he : mkEnv s = some e) :
    EnvOK e ∧ e.seats = s.seats ∧ e.L = s.L ∧ e.rho = s.rho ∧ e.marks = (s.marks.map markPt).toArray ∧
      ∀ m ∈ s.marks, 0 < m.1.d ∧ 0 < m.2.d := by
  unfold mkEnv at he
  split_ifs at he with h1 h2
  simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h1 h2
  split at he
  · cases he
  rename_i geo hgeo
  dsimp only at he
  split_ifs at he with h3
  simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := h3
  have hgood := allBelow_iff.1 l4
  have G := mkGeo_ok hgeo
  obtain rfl := Option.some.inj he
  refine ⟨?_, rfl, rfl, rfl, rfl, h2⟩
  have hdir : ∀ n, n < 4 * (geo.K + 1) →
      ((Array.range (4 * (geo.K + 1))).map (mkDir geo)).getD n default = mkDir geo n :=
    fun n hn => getD_map_range _ _ _ _ hn
  exact
    { geo := G
      L_n := h1.2
      L_d := h1.1.2
      seats := h1.1.1.1.1
      rho_n := h1.1.1.2
      rho_d := h1.1.1.1.2
      marks := by
        intro i hi
        have hm := getD_default_size _ i default hi
        simp only [List.mem_toArray, List.mem_map] at hm
        obtain ⟨m, hm, e1⟩ := hm
        dsimp only
        rw [← e1]
        exact (hdr_markPt m (h2 m hm).1 (h2 m hm).2).1
      dirs := by simp
      dir := hdir
      kap := by
        intro a ha
        have := hgood a ha
        simp only [Bool.and_eq_true] at this
        exact this.1.1.1
      sup := by
        intro a ha n hn
        dsimp only
        rw [getD_map_range _ _ _ _ ha]
        have hs : n < ((Array.range (4 * (geo.K + 1))).map (mkDir geo)).size := by simpa using hn
        unfold Env.dir
        dsimp only
        simp [Array.getD, hn]
      supSize := by
        intro a ha
        dsimp only
        rw [getD_map_range _ _ _ _ ha]
        simp
      aligned := by
        intro a ha b hb
        have := hgood a ha
        simp only [Bool.and_eq_true] at this
        exact allBelow_iff.1 this.1.2 b hb
      dep := by
        intro a ha
        have := hgood a ha
        simp only [Bool.and_eq_true] at this
        exact this.1.1.2
      len := l1
      len2 := l2
      wall := by
        intro a ha
        have := hgood a ha
        simp only [Bool.and_eq_true] at this
        exact this.2 }

/-- From lattice units back to the plane. -/
theorem mem_fat {cl : Cell} {z : ℝ × ℝ} (hz : z ∈ cl.set) : (z.1 / S, z.2 / S) ∈ hullR (fat cl) := by
  have hS := S_pos
  obtain ⟨u, hu, h1, h2⟩ := hz
  have hc := convex_hullR (fat cl)
  have key : hullP cl.pts ⊆ {u : ℝ × ℝ | ∀ x y : ℝ, |x| ≤ cl.r → |y| ≤ cl.r →
      ((u.1 + x) / S, (u.2 + y) / S) ∈ hullR (fat cl)} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩ x y hx hy
      have hr : (-(cl.r : ℝ)) ≤ cl.r := by have := Nat.cast_nonneg (α := ℝ) cl.r; linarith
      rw [abs_le] at hx hy
      have hx' : x ∈ segment ℝ (-(cl.r : ℝ)) cl.r := by rw [segment_eq_Icc hr]; exact hx
      have hy' : y ∈ segment ℝ (-(cl.r : ℝ)) cl.r := by rw [segment_eq_Icc hr]; exact hy
      obtain ⟨a, b, ha, hb, hab, ex⟩ := hx'
      obtain ⟨a', b', ha', hb', hab', ey⟩ := hy'
      have mem : ∀ q : Pt, q ∈ ([⟨p.x - cl.r, p.y - cl.r, S⟩, ⟨p.x + cl.r, p.y - cl.r, S⟩,
          ⟨p.x + cl.r, p.y + cl.r, S⟩, ⟨p.x - cl.r, p.y + cl.r, S⟩] : List Pt) →
          q.toR ∈ hullR (fat cl) := fun q hq =>
        toR_mem_hullR (by unfold fat; rw [List.mem_flatMap]; exact ⟨p, hp, hq⟩)
      have c1 := mem ⟨p.x - cl.r, p.y - cl.r, S⟩ (by simp)
      have c2 := mem ⟨p.x + cl.r, p.y - cl.r, S⟩ (by simp)
      have c3 := mem ⟨p.x + cl.r, p.y + cl.r, S⟩ (by simp)
      have c4 := mem ⟨p.x - cl.r, p.y + cl.r, S⟩ (by simp)
      have low := hc c1 c2 ha hb hab
      have high := hc c4 c3 ha hb hab
      have := hc low high ha' hb' hab'
      convert this using 1
      simp only [smul_eq_mul] at ex ey
      simp only [P.toR, Pt.toR, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      push_cast
      have e1 : b = 1 - a := by linarith
      have e2 : b' = 1 - a' := by linarith
      subst e1 e2
      ext
      · dsimp only; rw [← ex]; field_simp; ring
      · dsimp only; rw [← ey]; field_simp; ring
    · intro x hx y hy a b ha hb hab p q hp hq
      have := hc (hx p q hp hq) (hy p q hp hq) ha hb hab
      convert this using 1
      have e1 : b = 1 - a := by linarith
      subst e1
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring
  have := key hu (z.1 - u.1) (z.2 - u.2) h1 h2
  simpa using this

theorem fat_pos (cl : Cell) : PosPoly (fat cl) := by
  intro q hq
  unfold fat at hq
  rw [List.mem_flatMap] at hq
  obtain ⟨p, -, hq⟩ := hq
  have : (0 : ℤ) < (S : ℕ) := by norm_num [S]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> exact this

theorem lat_fat {cl : Cell} {c : ℝ × ℝ} (h : lat c ∈ cl.set) : c ∈ hullR (fat cl) := by
  have := mem_fat h
  have hS := S_pos.ne'
  simpa [lat, mul_div_cancel_left₀, hS] using this

theorem floor_near {x d : ℤ} (hd : 0 < d) (hx : 0 ≤ x) :
    |S * ((x : ℝ) / d) - ((((x * S) / d).toNat : ℕ) : ℝ)| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 ≤ (x * S) / d := Int.ediv_nonneg (mul_nonneg hx (by positivity)) hd.le
  have e1 : ((((x * S) / d).toNat : ℕ) : ℝ) = (((x * S) / d : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  have h1 : (((x * S) / d : ℤ) : ℝ) * d ≤ (x : ℝ) * S := by
    exact_mod_cast Int.ediv_mul_le (x * S) hd.ne'
  have h2 : (x : ℝ) * S < (((x * S) / d : ℤ) + 1 : ℝ) * d := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self (x * S) hd
  rw [e1]
  have e2 : S * ((x : ℝ) / d) = (x : ℝ) * S / d := by ring
  rw [e2, abs_le]
  constructor
  · have := (le_div_iff₀ hd').2 h1; linarith
  · have := (div_lt_iff₀ hd').2 h2; linarith

theorem mem_rnd {ps : Poly} (hps : nonneg ps = true) {c : ℝ × ℝ} (hc : c ∈ hullR ps) :
    lat c ∈ (⟨ps.map rnd, 1⟩ : Cell).set := by
  have key : hullR ps ⊆ {c | lat c ∈ Near (ps.map rnd) ((1 : ℕ) : ℝ)} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      have h1 := (List.all_eq_true.1 hps) p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      refine ⟨(rnd p).toR, mem_hullP (List.mem_map_of_mem hp), ?_, ?_⟩
      · have := floor_near h1.1.1 h1.1.2
        simpa [lat, Pt.toR, P.toR, rnd] using this
      · have := floor_near h1.1.1 h1.2
        simpa [lat, Pt.toR, P.toR, rnd] using this
    · intro x hx y hy a b ha hb hab
      have := convex_near _ _ hx hy ha hb hab
      show lat (a • x + b • y) ∈ Near (ps.map rnd) ((1 : ℕ) : ℝ)
      convert this using 1
      ext <;> simp [lat] <;> ring
  exact key hc

theorem foldl_keep {α : Type} {z : ℝ × ℝ} (f : Cell → α → Cell)
    (hf : ∀ c x, z ∈ c.set → z ∈ (f c x).set) (xs : List α) :
    ∀ c : Cell, z ∈ c.set → z ∈ (xs.foldl f c).set := by
  induction xs with
  | nil => intro c h; exact h
  | cons x xs ih => intro c h; exact ih _ (hf c x h)

section

variable {e : Env} (h : EnvOK e)
include h

/-- The starting cell of tile `i` in bin `a` holds the centre of its square. -/
theorem EnvOK.first_sound {i a : ℕ} (hi : i < e.marks.size) (ha : a < e.geo.K) {c : ℝ × ℝ} {θ : ℝ}
    (hbin : InBinA e.geo a θ) (hwall : Sq26.unitSquare c θ ⊆ Sq26.board e.L.toR)
    (hcore : Sq26.ownNorm c θ (e.marks.getD i default).toR ≤ e.rho.toR)
    (hnear : ∀ j, j < e.marks.size → Sq26.ownNorm c θ (e.marks.getD i default).toR ≤
      Sq26.ownNorm c θ (e.marks.getD j default).toR) : lat c ∈ (firstCell e i a).set := by
  have ra := h.geo.R_pos a ha.le
  have rb := h.geo.R_pos (a + 1) ha
  have h0 := mem_rnd (h.wall a ha) (mem_wallBox_of_inBinA h.L_d h.geo ha hwall hbin)
  have hc : ∀ q cl, badCore e a (e.marks.getD i default) q cl = true → lat c ∉ cl.set := by
    intro q cl hb hz
    unfold badCore at hb
    simp only [Bool.and_eq_true] at hb
    exact absurd hcore (not_le.2 (core_rule ra rb h.rho_d h.rho_n (h.marks i hi) q (fat_pos cl)
      hb.1 hb.2 hbin (lat_fat hz)))
  have hn : ∀ j, j < e.marks.size → ∀ q cl,
      badNear e a (e.marks.getD i default) (e.marks.getD j default) q cl = true →
      lat c ∉ cl.set := by
    intro j hj q cl hb hz
    unfold badNear at hb
    simp only [Bool.and_eq_true] at hb
    exact absurd (hnear j hj) (not_le.2 (near_rule ra rb (h.marks i hi) (h.marks j hj) q
      (fat_pos cl) hb.1 hb.2 hbin (lat_fat hz)))
  unfold firstCell
  dsimp only
  have step : ∀ js : List ℕ, (∀ j ∈ js, j < e.marks.size) → ∀ cl : Cell, lat c ∈ cl.set →
      lat c ∈ (js.foldl (fun c j => (List.range 4).foldl (fun c q =>
        (propose (nearHalves e a (e.marks.getD i default) (e.marks.getD j default) q) c.pts).foldl
          (cutIf (badNear e a (e.marks.getD i default) (e.marks.getD j default) q)) c) c)
        ((List.range 4).foldl (fun c q =>
          (propose (coreHalves e a (e.marks.getD i default) q) c.pts).foldl
            (cutIf (badCore e a (e.marks.getD i default) q)) c) cl)).set := by
    intro js hjs cl hz
    have h1 := foldl_keep (z := lat c) (fun c q =>
          (propose (coreHalves e a (e.marks.getD i default) q) c.pts).foldl
            (cutIf (badCore e a (e.marks.getD i default) q)) c)
      (fun c' q hz => foldl_cutIf_sound (hc q) _ hz) (List.range 4) cl hz
    revert h1
    generalize (List.range 4).foldl (fun c q =>
          (propose (coreHalves e a (e.marks.getD i default) q) c.pts).foldl
            (cutIf (badCore e a (e.marks.getD i default) q)) c) cl = cl1
    intro h1
    induction js generalizing cl1 with
    | nil => exact h1
    | cons j js ih =>
      rw [List.foldl_cons]
      apply ih (fun k hk => hjs k (List.mem_cons_of_mem _ hk))
      exact foldl_keep _ (fun c' q hz =>
        foldl_cutIf_sound (hn j (hjs j List.mem_cons_self) q) _ hz) _ _ h1
  have hlt : ∀ j ∈ (List.range e.marks.size).filter fun j =>
      j != i && closeTo (e.marks.getD i default) (e.marks.getD j default), j < e.marks.size :=
    fun j hj => List.mem_range.1 (List.mem_of_mem_filter hj)
  exact step _ hlt _ (step _ hlt _ (step _ hlt _ h0))

/-- One accepted tree excludes its class. -/
theorem EnvOK.closes_sound {n : ℕ} (hn : e.marks.size = n) {unused : List ℕ} {ops : List Op}
    (hcl : closes e (firstState e) unused ops = true) {A : Finset (Fin n)}
    (hA : ∀ i : Fin n, (i : ℕ) ∉ unused → i ∈ A) :
    Sq26.ClassExcluded e.L.toR (fun i : Fin n => (e.marks.getD i default).toR) e.rho.toR A := by
  apply Sq26.ClassExcluded.of_reduced
  intro c θ hθ hF
  have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  set c' : ℕ → ℝ × ℝ := fun i => if hi : i < n then c ⟨i, hi⟩ else 0 with hc'
  set θ' : ℕ → ℝ := fun i => if hi : i < n then θ ⟨i, hi⟩ else 0 with hθ'
  have hc1 : ∀ i (hi : i < n), c' i = c ⟨i, hi⟩ := fun i hi => by simp [hc', hi]
  have hθ1 : ∀ i (hi : i < n), θ' i = θ ⟨i, hi⟩ := fun i hi => by simp [hθ', hi]
  have hang : ∀ i, 0 ≤ θ' i ∧ θ' i ≤ Real.pi / 2 := by
    intro i
    by_cases hi : i < n
    · rw [hθ1 i hi]; exact ⟨(hθ _).1, (hθ _).2.le⟩
    · simp only [hθ', hi, dite_false]; exact ⟨le_rfl, hpi⟩
  choose b hb using fun i => h.bin (θ' i) (hang i).1 (hang i).2
  have hon : ∀ i, (inPlay e.marks.size unused).getD i false = true →
      ∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ A := by
    intro i hi
    by_cases hlt : i < e.marks.size
    · unfold inPlay at hi
      rw [getD_map_range _ _ _ _ hlt] at hi
      exact ⟨hn ▸ hlt, hA _ (by simpa using hi)⟩
    · simp [inPlay, Array.getD, hlt] at hi
  have hFam : Fam e (inPlay e.marks.size unused) c' θ' b :=
    { ang := hang
      bin := hb
      wall := by
        intro i hi
        obtain ⟨h1, h2⟩ := hon i hi
        rw [hc1 i h1, hθ1 i h1]
        exact hF.wall _ h2
      dis := by
        intro i hi j hj hij
        obtain ⟨h1, h2⟩ := hon i hi
        obtain ⟨h3, h4⟩ := hon j hj
        rw [hc1 i h1, hθ1 i h1, hc1 j h3, hθ1 j h3]
        exact hF.disjoint _ h2 _ h4 (by simpa using hij) }
  have hSt : InState (inPlay e.marks.size unused) c' b (firstState e) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hon i hi
    have hlt : i < e.marks.size := hn ▸ h1
    unfold firstState
    rw [getD_map_range _ _ _ _ hlt, getD_map_range _ _ _ _ (hb i).1]
    refine h.first_sound hlt (hb i).1 (hb i).2 ?_ ?_ ?_
    · rw [hc1 i h1, hθ1 i h1]; exact hF.wall _ h2
    · rw [hc1 i h1, hθ1 i h1]; exact hF.core _ h2
    · intro j hj
      rw [hc1 i h1, hθ1 i h1]
      exact hF.nearest _ h2 ⟨j, hn ▸ hj⟩
  unfold closes at hcl
  split at hcl
  · rename_i hr
    exact run_sound h hFam _ _ _ _ hr hSt
  · cases hcl

end

end

end Marks
