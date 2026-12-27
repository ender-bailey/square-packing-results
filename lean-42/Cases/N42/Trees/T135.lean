import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: fb8a2af5ec477d15

namespace Marks.N42

def u135 : List (List Nat) := [[13, 14, 25],
    [1, 20, 26],
    [0, 31, 34],
    [13, 15, 22],
    [6, 8, 30],
    [6, 9, 27],
    [0, 28, 36],
    [1, 2, 22],
    [2, 18, 33],
    [1, 7, 24]]

theorem t135 : board.accepts grid128 (include_str "T135.txt") u135 = true := by native_decide

end Marks.N42
