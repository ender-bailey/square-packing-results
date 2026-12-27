import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 31cd527a5d418eeb

namespace Marks.N42

def u198 : List (List Nat) := [[6, 12, 26],
    [6, 18, 25],
    [13, 27, 29],
    [0, 26, 28],
    [6, 23, 24],
    [1, 19, 24],
    [6, 14, 24],
    [0, 26, 34],
    [0, 29, 40],
    [1, 33, 34],
    [2, 28, 29]]

theorem t198 : board.accepts grid128 (include_str "T198.txt") u198 = true := by native_decide

end Marks.N42
