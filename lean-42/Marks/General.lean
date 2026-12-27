import Marks.Start
import MarksCheck.Board
import Sq26Lean.CP.Sound
import Std.Data.HashSet.Lemmas

/-! What accepted trees add up to, for any set of marks, any side, any number of squares and any
list of symmetries of the marks. Nothing here is special to one board: a new case needs only its
marks, trees and the four computations named in `Board.not_packs`. -/

namespace Marks

open SqCheck Sq26 Sq26.CPCheck

namespace Board

variable (B : Board)

abbrev N : ℕ := B.marks.length
def side : ℚ := (B.L.n : ℚ) / B.L.d
def rad : ℚ := (B.rho.n : ℚ) / B.rho.d

/-- Coordinates of the marks as rational numbers. -/
def marksQ : List (ℚ × ℚ) := B.marks.map fun m => ((m.1.n : ℚ) / m.1.d, (m.2.n : ℚ) / m.2.d)

/-! ### Symmetries -/

/-- `x` and `y` are swapped, then reflected, as the three flags say. -/
def moveQ (L : ℚ) (f : Bool × Bool × Bool) (p : ℚ × ℚ) : ℚ × ℚ :=
  let p := if f.1 then (p.2, p.1) else p
  let p := if f.2.1 then (L - p.1, p.2) else p
  if f.2.2 then (p.1, L - p.2) else p

/-- `s` lists where each mark goes under the symmetry with the flags `f`. -/
def symOk (f : Bool × Bool × Bool) (s : List ℕ) : Bool :=
  s.length == B.N && s.all (fun i => decide (i < B.N)) && decide s.Nodup &&
    (List.range B.N).all fun i =>
      decide (B.marksQ.getD (s.getD i 0) 0 = moveQ B.side f (B.marksQ.getD i 0))

/-- Every set of `r` marks is one of the sets in `us` after one of the symmetries. -/
def covers (r : ℕ) (syms : List (List ℕ)) (us : List (List ℕ)) : Bool :=
  let known := Std.HashSet.ofList us
  (List.sublistsLen r (List.range B.N)).all fun l => syms.any fun s =>
    known.contains ((l.map (s.getD · 0)).mergeSort (fun a b => decide (a ≤ b)))

noncomputable section

/-- The marks as points. -/
def pos (i : Fin B.N) : ℝ × ℝ := (((B.marksQ.getD i 0).1 : ℚ), ((B.marksQ.getD i 0).2 : ℚ))

/-- No packing leaves exactly the marks `u` without a square. -/
def Excl (u : List ℕ) : Prop :=
  ∀ A : Finset (Fin B.N), (∀ i : Fin B.N, (i : ℕ) ∉ u → i ∈ A) → ClassExcluded (B.side : ℝ) B.pos (B.rad : ℝ) A

variable {B}

/-- One accepted batch excludes its classes. -/
theorem excl_of_accepts {grid : Grid} {text : String} {us : List (List ℕ)}
    (h : B.accepts grid text us = true) {u : List ℕ} (hu : u ∈ us) : B.Excl u := by
  intro A hA
  unfold accepts at h
  split at h
  · cases h
  rename_i e he
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [← h1, List.mem_map] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  obtain ⟨hok, -, hL, hr, hm, hpos⟩ := mkEnv_ok he
  have hsize : e.marks.size = B.N := by rw [hm]; simp [setup]
  have := hok.closes_sound hsize (h2 t ht) hA
  have e1 : e.L.toR = (B.side : ℝ) := by rw [hL]; simp [setup, side, Frac.toR]
  have e2 : e.rho.toR = (B.rad : ℝ) := by rw [hr]; simp [setup, rad, Frac.toR]
  have e3 : (fun i : Fin B.N => (e.marks.getD i default).toR) = B.pos := by
    funext i
    have hi : (i : ℕ) < B.marks.length := i.isLt
    have a1 : e.marks.getD i default = markPt B.marks[(i : ℕ)] := by
      rw [hm]; simp [Array.getD, setup, hi]
    have a2 : B.marksQ.getD i 0 = ((B.marks[(i : ℕ)].1.n : ℚ) / B.marks[(i : ℕ)].1.d,
        (B.marks[(i : ℕ)].2.n : ℚ) / B.marks[(i : ℕ)].2.d) := by
      simp [marksQ, List.getD_eq_getElem?_getD, hi]
    have hp := hpos _ (List.getElem_mem hi)
    rw [a1, (hdr_markPt _ hp.1 hp.2).2]
    unfold pos
    rw [a2]
    simp [Frac.toR]
  rwa [e1, e2, e3] at this

theorem exists_perm {f : Bool × Bool × Bool} {s : List ℕ} (h : B.symOk f s = true) :
    ∃ σ : Equiv.Perm (Fin B.N), (∀ i, ((σ i : Fin B.N) : ℕ) = s.getD i 0) ∧
      IsMarkSym (B.side : ℝ) B.pos σ := by
  simp only [symOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hget : ∀ i : Fin B.N, s.getD i 0 = s[(i : ℕ)]'(by rw [h1]; exact i.isLt) := fun i => by
    simp [List.getD_eq_getElem?_getD, h1]
  have hlt : ∀ i : Fin B.N, s.getD i 0 < B.N := fun i => by
    rw [hget]; exact h2 _ (List.getElem_mem _)
  let g : Fin B.N → Fin B.N := fun i => ⟨s.getD i 0, hlt i⟩
  have hg : Function.Injective g := by
    intro i j hij
    have := congrArg Fin.val hij
    simp only [g] at this
    rw [hget, hget] at this
    exact Fin.ext ((List.Nodup.getElem_inj_iff h3).1 this)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg), fun i => rfl,
    ⟨⟨f.1, f.2.1, f.2.2⟩, fun i => ?_⟩⟩
  have := h4 i i.isLt
  show B.pos (g i) = _
  have hm : B.pos (g i) = (((moveQ B.side f (B.marksQ.getD i 0)).1 : ℝ),
      ((moveQ B.side f (B.marksQ.getD i 0)).2 : ℝ)) := by
    rw [← this]; rfl
  rw [hm]
  obtain ⟨a, b, c⟩ := f
  unfold pos
  cases a <;> cases b <;> cases c <;>
    simp [moveQ, BoardSym.pt, swapIf, flipXIf, flipYIf]

/-- **The general theorem.** `n` unit squares do not fit in the board if every unit square in it
has a mark in its core (`hcore`), the listed symmetries map the marks to marks (`hsym`), every set
of unused marks is in the list after a symmetry (`hcov`), and every listed set is excluded. -/
theorem not_packs {bins : List ℚ} {syms : List ((Bool × Bool × Bool) × List ℕ)}
    {us : List (List ℕ)} {n r : ℕ} (hr : B.N - n = r) (hrad : B.rad < 1 / 2)
    (hcore : cpCheck B.side B.rad B.marksQ bins = true)
    (hsym : (syms.all fun s => B.symOk s.1 s.2) = true)
    (hcov : B.covers r (syms.map (·.2)) us = true)
    (h : ∀ u ∈ us, B.Excl u) : ¬ Packs n (B.side : ℝ) := by
  have hCP : CP (B.side : ℝ) B.pos (B.rad : ℝ) := by
    refine cp_of_check (fun m hm => ?_) hcore
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
    have hl : B.marksQ.length = B.N := by simp [marksQ]
    exact ⟨⟨i, hl ▸ hi⟩, by simp [pos, List.getD_eq_getElem?_getD, hi]⟩
  have hrad' : (B.rad : ℝ) < 1 / 2 := by
    have : ((B.rad : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hrad
    simpa using this
  refine no_packing_of_classes_excluded hrad' hCP fun Un hUn => ?_
  have hc : Un.card = r := by rw [hUn, Fintype.card_fin, hr]
  set l := (List.range B.N).filter (fun i => ∃ j ∈ Un, (j : ℕ) = i) with hl
  have hmem : ∀ i, i ∈ l ↔ ∃ j ∈ Un, (j : ℕ) = i := fun i => by
    simp only [hl, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
    rintro ⟨j, -, rfl⟩
    exact j.isLt
  have hlen : l.length = r := by
    have hnd : l.Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd, ← hc, ← Finset.card_map Fin.valEmbedding]
    congr 1
    ext i
    rw [List.mem_toFinset, hmem, Finset.mem_map]
    rfl
  have hsub : l ∈ List.sublistsLen r (List.range B.N) :=
    List.mem_sublistsLen.2 ⟨List.filter_sublist, hlen⟩
  unfold covers at hcov
  simp only [List.all_eq_true] at hcov
  obtain ⟨s, hs, hk⟩ := List.any_eq_true.1 (hcov l hsub)
  obtain ⟨⟨f, s'⟩, hs', rfl⟩ := List.mem_map.1 hs
  rw [List.all_eq_true] at hsym
  obtain ⟨σ, hσ, hσs⟩ := exists_perm (hsym _ hs')
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem] at hk
  refine ⟨σ, hσs, h _ hk _ fun i hi => ?_⟩
  rw [Finset.mem_compl]
  intro him
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 him
  apply hi
  rw [List.mem_mergeSort]
  exact List.mem_map.2 ⟨j, (hmem j).2 ⟨j, hj, rfl⟩, (hσ j).symm⟩

end

end Board

end Marks
