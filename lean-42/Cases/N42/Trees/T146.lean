import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 64e7a9350de003e0

namespace Marks.N42

def u146 : List (List Nat) := [[6, 15, 33],
    [13, 14, 28],
    [0, 29, 38],
    [0, 27, 29],
    [1, 25, 38],
    [0, 4, 16],
    [7, 21, 27],
    [2, 7, 25],
    [7, 13, 24],
    [2, 15, 41],
    [2, 29, 35]]

theorem t146 : board.accepts grid128 (include_str "T146.txt") u146 = true := by native_decide

end Marks.N42
