import Cases.N42.Final

/-! The bound as a statement about every side. `Final.lean` excludes the side 6.94 itself. A packing in a smaller container is
also one in a larger container, so no smaller side works either. -/

namespace Marks.N42

open Sq26

/-- **`s(42) > 6.94`.** If 42 unit squares, at any positions and angles, fit without overlap in a square of side `L`, then
`L > 6.94`. -/
theorem side_gt {L : ℝ} (h : Packs 42 L) : 347 / 50 < L := by
  by_contra hL
  push Not at hL
  obtain ⟨c, θ, h1, h2⟩ := h
  exact not_packs ⟨c, θ, fun i z hz => by
    obtain ⟨a, b, e, f⟩ := h1 i hz
    exact ⟨a, b.trans hL, e, f.trans hL⟩, h2⟩

end Marks.N42

#print axioms Marks.N42.side_gt
