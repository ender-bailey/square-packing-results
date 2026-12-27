import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 007601b12353b310

namespace Marks.N42

def u070 : List (List Nat) := [[8, 29, 31],
    [6, 9, 25],
    [6, 15, 24],
    [0, 9, 38],
    [1, 6, 26],
    [15, 20, 28],
    [0, 22, 29],
    [7, 9, 30],
    [2, 6, 20],
    [1, 9, 15]]

theorem t070 : board.accepts grid128 (include_str "T070.txt") u070 = true := by native_decide

end Marks.N42
