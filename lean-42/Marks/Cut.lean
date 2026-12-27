import Marks.Geom

/-! Cutting a cell never loses a possible centre. -/

namespace Marks

open SqCheck

noncomputable section

theorem crossR_fwd (p q : P) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    crossR (-u) v p.toR q.toR = crossing p q u v := by
  have h1 : u + v ≠ 0 := by positivity
  have h2 : v - -u ≠ 0 := by rw [sub_neg_eq_add, add_comm]; exact h1
  ext <;> simp only [crossR, crossing, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, P.toR] <;> field_simp <;> ring

theorem crossR_bwd (p q : P) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    crossR (-v) u q.toR p.toR = crossing p q u v := by
  have h1 : u + v ≠ 0 := by positivity
  have h2 : u - -v ≠ 0 := by rw [sub_neg_eq_add]; exact h1
  ext <;> simp only [crossR, crossing, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, P.toR] <;> field_simp <;> ring

theorem ends_sound' (l : Line) {lo hi : List (ℕ × P)} (hlo : ∀ a ∈ lo, 0 < a.1 ∧
      l.d.dotR a.2.toR = l.c - a.1) (hhi : ∀ a ∈ hi, 0 < a.1 ∧ l.d.dotR a.2.toR = l.c + a.1)
    (m n : ℕ) (p q : P) (h3 : (m, p) ∈ lo) (h4 : (n, q) ∈ hi) :
    crossing p q m n ∈ Near (ends l lo hi) 1 :=
  @ends_sound l lo hi hlo hhi (m, p) (n, q) h3 h4

/-- Membership in the parts of a split, without the lists. -/
theorem split_parts (l : Line) {ps : List P} (hb : ∀ p ∈ ps, p.x ≤ H ∧ p.y ≤ H) :
    (∀ p ∈ ps, l.d.dotR p.toR ≤ l.c → p ∈ (split l ps).1) ∧
    (∀ p ∈ ps, l.c ≤ l.d.dotR p.toR → p ∈ (split l ps).2) ∧
    ∀ p ∈ ps, ∀ q ∈ ps, l.d.dotR p.toR < l.c → l.c < l.d.dotR q.toR →
      crossing p q (l.c - l.d.dotR p.toR) (l.d.dotR q.toR - l.c) ∈ Near (split l ps).1 1 ∧
      crossing p q (l.c - l.d.dotR p.toR) (l.d.dotR q.toR - l.c) ∈ Near (split l ps).2 1 := by
  set lo := ps.filterMap fun p => let v := l.d.dot p; if v < l.c then some (l.c - v, p) else none
    with hlo
  set hi := ps.filterMap fun p => let v := l.d.dot p; if l.c < v then some (v - l.c, p) else none
    with hhi
  have hd : ∀ p ∈ ps, (l.d.dot p : ℝ) = l.d.dotR p.toR := fun p hp =>
    l.d.dot_eq (hb p hp).1 (hb p hp).2
  have mlo : ∀ p ∈ ps, l.d.dot p < l.c → (l.c - l.d.dot p, p) ∈ lo := by
    intro p hp h
    rw [hlo, List.mem_filterMap]
    exact ⟨p, hp, by simp [h]⟩
  have mhi : ∀ p ∈ ps, l.c < l.d.dot p → (l.d.dot p - l.c, p) ∈ hi := by
    intro p hp h
    rw [hhi, List.mem_filterMap]
    exact ⟨p, hp, by simp [h]⟩
  have plo : ∀ a ∈ lo, 0 < a.1 ∧ l.d.dotR a.2.toR = l.c - a.1 := by
    intro a ha
    rw [hlo, List.mem_filterMap] at ha
    obtain ⟨p, hp, h⟩ := ha
    dsimp only at h
    split_ifs at h with h'
    obtain rfl := Option.some.inj h
    refine ⟨by dsimp only; omega, ?_⟩
    dsimp only
    rw [← hd p hp, Nat.cast_sub h'.le]; ring
  have phi : ∀ a ∈ hi, 0 < a.1 ∧ l.d.dotR a.2.toR = l.c + a.1 := by
    intro a ha
    rw [hhi, List.mem_filterMap] at ha
    obtain ⟨p, hp, h⟩ := ha
    dsimp only at h
    split_ifs at h with h'
    obtain rfl := Option.some.inj h
    refine ⟨by dsimp only; omega, ?_⟩
    dsimp only
    rw [← hd p hp, Nat.cast_sub h'.le]; ring
  have e : split l ps = (lo.map (·.2) ++ (ps.filter (fun p => l.d.dot p == l.c) ++ ends l lo hi),
      hi.map (·.2) ++ (ps.filter (fun p => l.d.dot p == l.c) ++ ends l lo hi)) := rfl
  rw [e]
  clear_value lo hi
  refine ⟨?_, ?_, ?_⟩
  · intro p hp h
    have h' : l.d.dot p ≤ l.c := by exact_mod_cast (hd p hp).trans_le h
    rcases h'.lt_or_eq with h1 | h1
    · exact List.mem_append_left _ (List.mem_map.2 ⟨_, mlo p hp h1, rfl⟩)
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_filter.2 ⟨hp, by simp [h1]⟩))
  · intro p hp h
    have h' : l.c ≤ l.d.dot p := by exact_mod_cast h.trans_eq (hd p hp).symm
    rcases h'.lt_or_eq with h1 | h1
    · exact List.mem_append_left _ (List.mem_map.2 ⟨_, mhi p hp h1, rfl⟩)
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_filter.2 ⟨hp, by simp [h1]⟩))
  · intro p hp q hq h1 h2
    rw [← hd p hp] at h1 ⊢
    rw [← hd q hq] at h2 ⊢
    have h1' : l.d.dot p < l.c := by exact_mod_cast h1
    have h2' : l.c < l.d.dot q := by exact_mod_cast h2
    have h := ends_sound' l plo phi _ _ p q (mlo p hp h1') (mhi q hq h2')
    rw [Nat.cast_sub h1'.le, Nat.cast_sub h2'.le] at h
    exact ⟨Near.subset (ps := ends l lo hi) (fun p hp => List.mem_append_right _ (List.mem_append_right _ hp)) h,
      Near.subset (ps := ends l lo hi) (fun p hp => List.mem_append_right _ (List.mem_append_right _ hp)) h⟩

/-- Both parts of a split contain their half of the hull, to within 1. -/
theorem split_sound (l : Line) {ps : List P} (hb : inBox ps = true) {u : ℝ × ℝ}
    (hu : u ∈ hullP ps) :
    (l.d.dotR u ≤ l.c → u ∈ Near (split l ps).1 1) ∧
      ((l.c : ℝ) ≤ l.d.dotR u → u ∈ Near (split l ps).2 1) := by
  rw [inBox_iff] at hb
  obtain ⟨m1, m2, m3⟩ := split_parts l hb
  constructor
  · intro h
    refine hull_cut_real (fun x => l.c - l.d.dotR x) ?_ (s := {x | ∃ p ∈ ps, p.toR = x})
      (convex_near _ _) ?_ ?_ hu (by linarith)
    · intro α β x y hαβ
      rw [dotR_comb _ _ _ _ _ hαβ]
      linear_combination (-(l.c : ℝ)) * hαβ
    · rintro _ ⟨p, hp, rfl⟩ hg
      exact mem_near (m1 p hp (by linarith)) zero_le_one
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hgp hgq
      have h3 := (m3 q hq p hp (by linarith) (by linarith)).1
      rw [← crossR_bwd q p (by linarith) (by linarith)] at h3
      rwa [neg_sub] at h3
  · intro h
    refine hull_cut_real (fun x => l.d.dotR x - l.c) ?_ (s := {x | ∃ p ∈ ps, p.toR = x})
      (convex_near _ _) ?_ ?_ hu (by linarith)
    · intro α β x y hαβ
      rw [dotR_comb _ _ _ _ _ hαβ]
      linear_combination ((l.c : ℝ)) * hαβ
    · rintro _ ⟨p, hp, rfl⟩ hg
      exact mem_near (m2 p hp (by linarith)) zero_le_one
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hgp hgq
      have h3 := (m3 p hp q hq (by linarith) (by linarith)).2
      rw [← crossR_fwd p q (by linarith) (by linarith)] at h3
      rwa [neg_sub] at h3

theorem keep_sound {c : Cell} {l : Line} {z : ℝ × ℝ} (hz : z ∈ c.set) (h : l.d.dotR z ≤ l.c) :
    z ∈ (keep c l).set := by
  unfold keep
  dsimp only
  split_ifs with hc
  · exact hz
  · have hb : inBox c.pts = true := by
      by_contra hb
      exact hc (by simp [hb])
    obtain ⟨u, hu, h1, h2⟩ := hz
    -- `u` is within the error radius of the line
    have hu' : l.d.dotR u ≤ ((l.c + (l.d.ax + l.d.ay) * c.r : ℕ) : ℝ) := by
      have e1 : (l.d.vec.1 : ℝ) * (u.1 - z.1) ≤ |(l.d.vec.1 : ℝ)| * c.r :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      have e2 : (l.d.vec.2 : ℝ) * (u.2 - z.2) ≤ |(l.d.vec.2 : ℝ)| * c.r :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      have e3 := l.d.abs_vec
      have e4 : (|(l.d.vec.1 : ℝ)| + |(l.d.vec.2 : ℝ)|) * c.r = (l.d.ax + l.d.ay) * c.r := by rw [e3]
      push_cast
      simp only [Dir.dotR] at h ⊢
      linarith
    have := (split_sound ⟨l.d, l.c + (l.d.ax + l.d.ay) * c.r⟩ hb hu).1 hu'
    obtain ⟨v, hv, h3, h4⟩ := this
    refine ⟨v, hv, ?_, ?_⟩ <;> push_cast <;> rw [abs_le] at * <;> constructor <;> linarith

theorem cutIf_sound {bad : Cell → Bool} {z : ℝ × ℝ} (hbad : ∀ c, bad c = true → z ∉ c.set)
    {c : Cell} (l : Line) (hz : z ∈ c.set) : z ∈ (cutIf bad c l).set := by
  unfold cutIf
  dsimp only
  split_ifs with hc hb he
  · exact hz
  rotate_right
  · exact hz
  all_goals
    have hbx : inBox c.pts = true := by
      by_contra hb
      exact hc (by simp [hb])
    obtain ⟨u, hu, h1, h2⟩ := hz
    have hsp := split_sound l hbx hu
    have away : ¬ (l.c : ℝ) ≤ l.d.dotR u := by
      intro h
      obtain ⟨v, hv, h3, h4⟩ := hsp.2 h
      refine hbad _ hb ⟨v, hv, ?_, ?_⟩ <;> push_cast <;> rw [abs_le] at * <;> constructor <;>
        linarith
  · exfalso
    apply away
    rw [List.all_eq_true] at he
    have := hullP_le (a := -(l.d.vec.1 : ℝ)) (b := -(l.d.vec.2 : ℝ)) (M := l.d.shift - l.c)
      (fun p hp => by
        have h5 : l.c ≤ l.d.dot p := Nat.le_of_ble_eq_true (he p hp)
        have h6 : (l.c : ℝ) ≤ l.d.dotR p.toR := by
          rw [← l.d.dot_eq (inBox_iff.1 hbx p hp).1 (inBox_iff.1 hbx p hp).2]
          exact_mod_cast h5
        simp only [Dir.dotR, P.toR] at h6
        linarith) hu
    simp only [Dir.dotR]
    linarith
  · obtain ⟨v, hv, h3, h4⟩ := hsp.1 (not_le.1 away).le
    refine ⟨v, hv, ?_, ?_⟩ <;> push_cast <;> rw [abs_le] at * <;> constructor <;> linarith

theorem foldl_cutIf_sound {bad : Cell → Bool} {z : ℝ × ℝ} (hbad : ∀ c, bad c = true → z ∉ c.set)
    (ls : List Line) : ∀ {c : Cell}, z ∈ c.set → z ∈ (ls.foldl (cutIf bad) c).set := by
  induction ls with
  | nil => intro c h; exact h
  | cons l ls ih => intro c h; exact ih (cutIf_sound hbad l h)

end

end Marks
