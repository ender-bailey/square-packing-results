import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 7684df090d573414

namespace Marks.N42

def u226 : List (List Nat) := [[8, 22, 26],
    [6, 10, 36],
    [0, 13, 36],
    [13, 21, 29],
    [7, 17, 29],
    [0, 22, 35],
    [0, 2, 43],
    [2, 17, 25],
    [8, 15, 20],
    [6, 9, 14],
    [0, 2, 7]]

theorem t226 : board.accepts grid128 (include_str "T226.txt") u226 = true := by native_decide

end Marks.N42
