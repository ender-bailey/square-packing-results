import MarksCheck.Parse

/-! A container with its marks, and what it means that proof trees for it are accepted. -/

namespace Marks

open SqCheck

/-- A square container with its marks. The angle grid is not part of it: trees made for different
grids can be used together. -/
structure Board where
  L : Frac                        -- side of the container
  rho : Frac                      -- every unit square has a mark this close to its centre
  marks : List (Frac × Frac)
  seats : Nat                     -- so many long chords do not fit on a line: the side, rounded up

/-- The board with an angle grid, as the checker reads it. -/
def Board.setup (B : Board) (grid : List (Int × Int)) : Setup := ⟨B.L, B.seats, B.rho, B.marks, grid⟩

/-- Ends of the angle bins of a quarter turn from 0 to 45 degrees, as tangents. -/
abbrev Grid := List (Int × Int)

/-- The trees in `text` are for the sets `us` of unused marks, in this order, and all are accepted. -/
def Board.accepts (B : Board) (grid : Grid) (text : String) (us : List (List Nat)) : Bool :=
  match mkEnv (B.setup grid) with
  | none => false
  | some e =>
    let st := firstState e
    let ts := readTrees text
    ts.map (·.1) == us && ts.all fun t => closes e st t.1 t.2

end Marks
