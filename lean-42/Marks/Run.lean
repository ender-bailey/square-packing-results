import Marks.Lines

/-! A finished proof tree leaves no packing. -/

namespace Marks

open SqCheck

noncomputable section

/-- Squares `i` with `on i`, each with an angle bin `b i` that contains its angle. -/
structure Fam (e : Env) (on : Array Bool) (c : ℕ → ℝ × ℝ) (θ : ℕ → ℝ) (b : ℕ → ℕ) : Prop where
  ang : ∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi / 2
  bin : ∀ i, b i < e.geo.K ∧ InBinA e.geo (b i) (θ i)
  wall : ∀ i, on.getD i false = true → Sq26.unitSquare (c i) (θ i) ⊆ Sq26.board e.L.toR
  dis : ∀ i, on.getD i false = true → ∀ j, on.getD j false = true → i ≠ j →
    Disjoint (Sq26.openSquare (c i) (θ i)) (Sq26.openSquare (c j) (θ j))

/-- Every square is where the state allows it. -/
def InState (on : Array Bool) (c : ℕ → ℝ × ℝ) (b : ℕ → ℕ) (st : State) : Prop :=
  ∀ i, on.getD i false = true → lat (c i) ∈ ((st.getD i #[]).getD (b i) noCell).set

theorem getD_mapIdx {t : Tile} (f : ℕ → Cell → Cell) {a : ℕ} {z : ℝ × ℝ}
    (hz : z ∈ (t.getD a noCell).set) :
    (t.mapIdx f).getD a noCell = f a (t.getD a noCell) := by
  have ha := lt_size_of_mem hz
  simp [Array.getD, ha]

theorem lt_size_state {st : State} {i a : ℕ} {z : ℝ × ℝ}
    (hz : z ∈ ((st.getD i #[]).getD a noCell).set) : i < st.size := by
  by_contra hn
  have : st.getD i #[] = #[] := by simp [Array.getD, hn]
  rw [this] at hz
  exact absurd (lt_size_of_mem hz) (by simp)

variable {e : Env} {on : Array Bool} {c : ℕ → ℝ × ℝ} {θ : ℕ → ℝ} {b : ℕ → ℕ}

/-- Changing tile `i` by a map that keeps the square's centre. -/
theorem InState.modify {st : State} (hs : InState on c b st) (i : ℕ) (f : Tile → Tile)
    (hf : on.getD i false = true → ∀ t : Tile, lat (c i) ∈ (t.getD (b i) noCell).set →
      lat (c i) ∈ ((f t).getD (b i) noCell).set) : InState on c b (st.modify i f) := by
  intro k hk
  have hz := hs k hk
  have hlt := lt_size_state hz
  by_cases hik : i = k
  · subst hik
    have : (st.modify i f).getD i #[] = f (st.getD i #[]) := by
      simp [Array.getD, hlt, Array.getElem_modify]
    rw [this]
    exact hf hk _ hz
  · have : (st.modify i f).getD k #[] = st.getD k #[] := by
      simp [Array.getD, hlt, Array.getElem_modify, hik]
    rw [this]; exact hz

theorem pairCell_sound {l : Array ℕ} {hv : FloatArray} {z : ℝ × ℝ} {cl : Cell} {a : Thunk Ask}
    (ha : a.get = ⟨l, hv⟩) (hbad : ∀ c, badPair e l c = true → z ∉ c.set) (hz : z ∈ cl.set) :
    z ∈ (pairCell e a cl).set := by
  unfold pairCell
  by_cases h1 : cl.pts.isEmpty = true
  · rw [ite_eq_left h1]; exact hz
  · rw [ite_eq_right h1]
    have hl : a.get.lim = l := by rw [ha]
    dsimp only
    rw [hl]
    split
    · exact hz
    · exact foldl_cutIf_sound (fun c hc => hbad c (badPairF_sound hc)) _ hz

theorem pairStep_sound (h : EnvOK e) (hF : Fam e on c θ b) {st : State}
    (hs : InState on c b st) {j : ℕ} (hj : on.getD j false = true) (is : List ℕ) :
    InState on c b (pairStep e st j is) := by
  have hzj := hs j hj
  unfold pairStep
  dsimp only
  set M := (st.getD j #[]).map (reaches e) with hM
  set lims := (Array.range e.geo.K).map fun a => Thunk.mk fun _ =>
    (⟨limits e (ownOf e M) (phiOf e M) a, halves e (limits e (ownOf e M) (phiOf e M) a) 0⟩ : Ask) with hlims
  suffices H : ∀ s, InState on c b s → InState on c b (is.foldl (fun st i =>
      if i == j then st
      else st.modify i fun t => t.mapIdx fun a c =>
        pairCell e (lims.getD a (Thunk.pure ⟨#[], .empty⟩)) c) s) from H st hs
  induction is with
  | nil => intro s hs; exact hs
  | cons i is ih =>
    intro s hs
    rw [List.foldl_cons]
    apply ih
    split_ifs with hij
    · exact hs
    · refine hs.modify i _ fun hi t hz => ?_
      rw [getD_mapIdx _ hz]
      obtain ⟨hbi, hbin⟩ := hF.bin i
      obtain ⟨hbj, hbinj⟩ := hF.bin j
      have hne : i ≠ j := by simpa using hij
      refine pairCell_sound (l := limits e (ownOf e M) (phiOf e M) (b i))
        (hv := halves e (limits e (ownOf e M) (phiOf e M) (b i)) 0) ?_ ?_ hz
      · rw [hlims, getD_map_range _ _ _ _ hbi]; rfl
      · intro c' hc'
        exact h.badPair_sound hbi (hF.dis i hi j hj hne) hbin hbj hbinj hzj c' hc'

/-! ### Lines -/

theorem below_dot (ax v : ℕ) (z : ℝ × ℝ) : (below ax v).d.dotR z = co ax z := by
  unfold below co
  split <;> simp [Dir.dotR, Dir.shift, Dir.vec]

theorem above_dot (ax v : ℕ) (z : ℝ × ℝ) : (above ax v).d.dotR z = H - co ax z := by
  unfold above co
  split <;> simp [Dir.dotR, Dir.shift, Dir.vec] <;> ring

theorem sub_le_cast (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : a ≤ a - b + b)

theorem keep_below {cl : Cell} {z : ℝ × ℝ} {ax v : ℕ} (hz : z ∈ cl.set) (hv : co ax z ≤ v) :
    z ∈ (keep cl (below ax v)).set :=
  keep_sound hz (by rw [below_dot]; exact hv)

theorem keep_above {cl : Cell} {z : ℝ × ℝ} {ax v : ℕ} (hz : z ∈ cl.set) (hv : (v : ℝ) ≤ co ax z) :
    z ∈ (keep cl (above ax v)).set :=
  keep_sound hz (by
    rw [above_dot]
    have : (above ax v).c = H - v := rfl
    rw [this]
    have := sub_le_cast H v
    linarith)

theorem keep_aboveLess {cl : Cell} {z : ℝ × ℝ} {ax v D : ℕ} (hz : z ∈ cl.set)
    (hv : (v : ℝ) - D ≤ co ax z) : z ∈ (keep cl (aboveLess ax v D)).set :=
  keep_sound hz (by
    have h1 : (aboveLess ax v D).d = (above ax v).d := rfl
    have h2 : (aboveLess ax v D).c = H + D - v := rfl
    rw [h1, above_dot, h2]
    have := sub_le_cast (H + D) v
    push_cast at this
    linarith)

/-- One of the three branches at a line keeps the square. -/
theorem part_sound {st : State} (hs : InState on c b st) (i ax v : ℕ) :
    ∃ w, w < 3 ∧ InState on c b (st.modify i fun t => part e t ax v w) := by
  set D := e.dep.getD (b i) 0 - slack with hD
  set x := co ax (lat (c i)) with hx
  have key : ∀ w, (∀ cl : Cell, lat (c i) ∈ cl.set →
      lat (c i) ∈ (if w == 0 then keep cl (below ax (v - D))
        else if w == 1 then keep cl (above ax (v + D))
        else keep (keep cl (below ax (v + D))) (aboveLess ax v D)).set) →
      InState on c b (st.modify i fun t => part e t ax v w) := by
    intro w hw
    refine hs.modify i _ fun _ t hz => ?_
    unfold part
    rw [getD_mapIdx _ hz]
    exact hw _ hz
  by_cases h1 : x ≤ v - D
  · exact ⟨0, by omega, key 0 fun cl hz => keep_below hz (h1.trans (sub_le_cast v D))⟩
  · by_cases h2 : (v : ℝ) + D ≤ x
    · exact ⟨1, by omega, key 1 fun cl hz => keep_above hz (by push_cast; exact h2)⟩
    · refine ⟨2, by omega, key 2 fun cl hz => ?_⟩
      exact keep_aboveLess (keep_below hz (by push_cast; linarith)) (by linarith)

theorem halve_sound {st : State} (hs : InState on c b st) (i ax v : ℕ) :
    ∃ w, w < 2 ∧ InState on c b (st.modify i fun t => halve t ax v w) := by
  have key : ∀ w, (∀ cl : Cell, lat (c i) ∈ cl.set →
      lat (c i) ∈ (if w == 0 then keep cl (below ax v) else keep cl (above ax v)).set) →
      InState on c b (st.modify i fun t => halve t ax v w) := by
    intro w hw
    refine hs.modify i _ fun _ t hz => ?_
    unfold halve
    rw [getD_map' _ _ _ noCell _ (lt_size_of_mem hz)]
    exact hw _ hz
  rcases le_total (co ax (lat (c i))) v with h | h
  · exact ⟨0, by omega, key 0 fun cl hz => keep_below hz h⟩
  · exact ⟨1, by omega, key 1 fun cl hz => keep_above hz h⟩

/-- Bounds on one coordinate of the corners bound the centre. -/
theorem co_bounds {cl : Cell} {z : ℝ × ℝ} (hz : z ∈ cl.set) (ax : ℕ) {l u : ℝ}
    (hl : ∀ p ∈ cl.pts, l + cl.r ≤ (coord ax p : ℕ)) (hu : ∀ p ∈ cl.pts, ((coord ax p : ℕ) : ℝ) + cl.r ≤ u) :
    l ≤ co ax z ∧ co ax z ≤ u := by
  by_cases hax : (ax == 0) = true
  · simp only [coord, hax, ite_true] at hl hu
    simp only [co, hax, ite_true]
    have h1 := near_le (a := 1) (b := 0) (M := u - cl.r) (fun p hp => by have := hu p hp; linarith) hz
    have h2 := near_le (a := -1) (b := 0) (M := -l - cl.r) (fun p hp => by have := hl p hp; linarith) hz
    simp only [abs_neg, abs_one, abs_zero] at h1 h2
    constructor <;> linarith
  · simp only [coord, hax] at hl hu
    simp only [co, hax]
    simp only [Bool.false_eq_true, ite_false] at hl hu ⊢
    have h1 := near_le (a := 0) (b := 1) (M := u - cl.r) (fun p hp => by have := hu p hp; linarith) hz
    have h2 := near_le (a := 0) (b := -1) (M := -l - cl.r) (fun p hp => by have := hl p hp; linarith) hz
    simp only [abs_neg, abs_one, abs_zero] at h1 h2
    constructor <;> linarith

theorem central_sound (hF : Fam e on c θ b) {st : State} (hs : InState on c b st) {i ax v : ℕ}
    (hi : on.getD i false = true) (hc : central e (st.getD i #[]) ax v = true) :
    |co ax (lat (c i)) - v| ≤ (e.dep.getD (b i) 0 : ℕ) := by
  have h1 := allBelow_iff.1 hc (b i) (hF.bin i).1
  dsimp only at h1
  rw [List.all_eq_true] at h1
  obtain ⟨h2, h3⟩ := co_bounds (hs i hi) ax (l := (v : ℝ) - (e.dep.getD (b i) 0 : ℕ))
    (u := (v : ℝ) + (e.dep.getD (b i) 0 : ℕ))
    (fun p hp => by
      have := h1 p hp
      simp only [Bool.and_eq_true, Nat.ble_eq] at this
      have : ((v + ((st.getD i #[]).getD (b i) noCell).r : ℕ) : ℝ) ≤
        ((coord ax p + e.dep.getD (b i) 0 : ℕ) : ℝ) := by exact_mod_cast this.2
      push_cast at this
      linarith)
    (fun p hp => by
      have := h1 p hp
      simp only [Bool.and_eq_true, Nat.ble_eq] at this
      exact_mod_cast this.1)
  rw [abs_le]
  constructor <;> linarith

theorem distinct_iff {ts : List ℕ} : distinct ts = true ↔ ts.Nodup := by
  induction ts with
  | nil => simp [distinct]
  | cons t ts ih => simp [distinct, ih]

/-- What `crowd` says about the squares. -/
theorem crowd_sound (hF : Fam e on c θ b) {st : State} (hs : InState on c b st) {n ax v : ℕ}
    {ts : List ℕ} (hc : crowd e on st n ax v ts = true) :
    ts.toFinset.card = n ∧ ∀ i ∈ ts, on.getD i false = true ∧
      |co ax (lat (c i)) - v| ≤ (e.dep.getD (b i) 0 : ℕ) := by
  simp only [crowd, Bool.and_eq_true, beq_iff_eq, distinct_iff, List.all_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  exact ⟨by rw [List.toFinset_card_of_nodup h2, h1], fun i hi =>
    ⟨(h3 i hi).1, central_sound hF hs (h3 i hi).1 (h3 i hi).2⟩⟩

theorem full_sound (h : EnvOK e) (hF : Fam e on c θ b) {st : State} (hs : InState on c b st)
    {ax v : ℕ} {ts : List ℕ} (hc : crowd e on st e.seats ax v ts = true) : False := by
  obtain ⟨h1, h2⟩ := crowd_sound hF hs hc
  exact h.seven ts.toFinset h1 hF.ang (fun i hi => hF.wall i (h2 i (List.mem_toFinset.1 hi)).1)
    (fun i hi j hj hij => hF.dis i (h2 i (List.mem_toFinset.1 hi)).1 j
      (h2 j (List.mem_toFinset.1 hj)).1 hij) ax v
    (fun i hi => ⟨b i, (hF.bin i).1, (hF.bin i).2, (h2 i (List.mem_toFinset.1 hi)).2⟩)

theorem cropStep_sound (h : EnvOK e) (hF : Fam e on c θ b) {st : State} (hs : InState on c b st)
    (ax v1 v2 : ℕ) (six js : List ℕ) : InState on c b (cropStep e on st ax v1 v2 six js) := by
  unfold cropStep
  split_ifs with hc
  swap
  · exact hs
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨hv, hc1⟩, hc2⟩ := hc
  obtain ⟨n1, k1⟩ := crowd_sound hF hs hc1
  obtain ⟨-, k2⟩ := crowd_sound hF hs hc2
  have hv' : (v1 : ℝ) ≤ v2 := by exact_mod_cast hv
  -- a square of another tile cannot come close to a line between `v1` and `v2`
  have away : ∀ j, on.getD j false = true → j ∉ six → ∀ cl : Cell,
      badLine e (b j) ax v1 v2 cl = true → lat (c j) ∉ cl.set := by
    intro j hj hj6 cl hbad hz
    unfold badLine at hbad
    dsimp only at hbad
    rw [List.all_eq_true] at hbad
    set D := e.dep.getD (b j) 0 with hD
    obtain ⟨l1, l2⟩ := co_bounds hz ax (l := (v1 : ℝ) - D) (u := (v2 : ℝ) + D)
      (fun p hp => by
        have := hbad p hp
        simp only [Bool.and_eq_true, Nat.ble_eq] at this
        have : ((v1 + cl.r : ℕ) : ℝ) ≤ ((coord ax p + D : ℕ) : ℝ) := by exact_mod_cast this.1
        push_cast at this
        linarith)
      (fun p hp => by
        have := hbad p hp
        simp only [Bool.and_eq_true, Nat.ble_eq] at this
        exact_mod_cast this.2)
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    obtain ⟨v, w1, w2, w3⟩ : ∃ v : ℝ, (v1 : ℝ) ≤ v ∧ v ≤ v2 ∧ |co ax (lat (c j)) - v| ≤ D := by
      rcases le_total (co ax (lat (c j))) v1 with g | g
      · exact ⟨v1, le_rfl, hv', by rw [abs_le]; constructor <;> linarith⟩
      · rcases le_total (co ax (lat (c j))) v2 with g' | g'
        · exact ⟨_, g, g', by rw [sub_self, abs_zero]; exact hD0⟩
        · exact ⟨v2, hv', le_rfl, by rw [abs_le]; constructor <;> linarith⟩
    have hmem : ∀ i ∈ insert j six.toFinset, on.getD i false = true ∧
        |co ax (lat (c i)) - v| ≤ (e.dep.getD (b i) 0 : ℕ) := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨hj, w3⟩
      · obtain ⟨o1, p1⟩ := k1 i (List.mem_toFinset.1 hi)
        obtain ⟨-, p2⟩ := k2 i (List.mem_toFinset.1 hi)
        refine ⟨o1, ?_⟩
        rw [abs_le] at p1 p2 ⊢
        constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]
    exact h.seven (insert j six.toFinset)
      (by rw [Finset.card_insert_of_notMem (by simpa using hj6), n1]; have := h.seats; omega) hF.ang
      (fun i hi => hF.wall i (hmem i hi).1)
      (fun i hi k hk hik => hF.dis i (hmem i hi).1 k (hmem k hk).1 hik) ax v
      (fun i hi => ⟨b i, (hF.bin i).1, (hF.bin i).2, (hmem i hi).2⟩)
  suffices H : ∀ s, InState on c b s → InState on c b (js.foldl (fun st j =>
      if six.contains j then st
      else st.modify j fun t => t.mapIdx fun a c => cropCell e ax v1 v2 a c) s) from H st hs
  clear hs hc1 hc2
  induction js with
  | nil => intro s hs; exact hs
  | cons j js ih =>
    intro s hs
    rw [List.foldl_cons]
    apply ih
    split_ifs with hj6
    · exact hs
    · refine hs.modify j _ fun hj t hz => ?_
      rw [getD_mapIdx _ hz]
      unfold cropCell
      dsimp only
      split_ifs
      · exact hz
      · have := away j hj (by simpa using hj6)
        exact cutIf_sound this _ (cutIf_sound this _ hz)

theorem dead_sound {st : State} (hs : InState on c b st) {i : ℕ} (hi : on.getD i false = true)
    (hd : isDead (st.getD i #[]) = true) : False := by
  have hz := hs i hi
  have hlt := lt_size_of_mem hz
  unfold isDead at hd
  rw [Array.all_eq_true] at hd
  have h1 := hd (b i) hlt
  have h2 : (st.getD i #[]).getD (b i) noCell = (st.getD i #[])[b i] := by
    rw [Array.getD, dite_eq_left hlt]
    rfl
  rw [h2] at hz
  rw [List.isEmpty_iff] at h1
  unfold Cell.set at hz
  rw [h1] at hz
  exact near_nil _ _ hz

/-- A tree that is accepted leaves no family of squares in the state. -/
theorem run_sound (h : EnvOK e) (hF : Fam e on c θ b) : ∀ (fuel : ℕ) (st : State)
    (ops r : List Op), run e on fuel st ops = some r → InState on c b st → False := by
  intro fuel
  induction fuel with
  | zero => intro st ops r hr; simp [run] at hr
  | succ fuel ih =>
    intro st ops r hr hs
    unfold run at hr
    split at hr
    · simp at hr
    · split_ifs at hr with hj
      exact ih _ _ _ hr (pairStep_sound h hF hs hj _)
    · exact ih _ _ _ hr (cropStep_sound h hF hs _ _ _ _ _)
    · split_ifs at hr with hj
      rw [Bool.and_eq_true] at hj
      exact dead_sound hs hj.1 hj.2
    · split_ifs at hr with hj
      exact full_sound h hF hs hj
    · rename_i i ax v rest
      obtain ⟨w, hw, hs'⟩ := part_sound (e := e) hs i ax v
      split at hr
      · simp at hr
      · rename_i r1 h1
        split at hr
        · simp at hr
        · rename_i r2 h2
          have : w = 0 ∨ w = 1 ∨ w = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact ih _ _ _ h1 hs'
          · exact ih _ _ _ h2 hs'
          · exact ih _ _ _ hr hs'
    · rename_i i ax v rest
      obtain ⟨w, hw, hs'⟩ := halve_sound hs i ax v
      split at hr
      · simp at hr
      · rename_i r1 h1
        have : w = 0 ∨ w = 1 := by omega
        rcases this with rfl | rfl
        · exact ih _ _ _ h1 hs'
        · exact ih _ _ _ hr hs'

end

end Marks
