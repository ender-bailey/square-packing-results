import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 496f48a0ea67a206

namespace Marks.N42

def u201 : List (List Nat) := [[7, 26, 28],
    [6, 17, 28],
    [6, 28, 29],
    [1, 17, 28],
    [7, 9, 26],
    [2, 27, 30],
    [8, 13, 24],
    [0, 4, 14],
    [0, 1, 40],
    [0, 1, 41],
    [7, 8, 20]]

theorem t201 : board.accepts grid128 (include_str "T201.txt") u201 = true := by native_decide

end Marks.N42
