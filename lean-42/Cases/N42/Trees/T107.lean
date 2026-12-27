import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 232649c5355d5347

namespace Marks.N42

def u107 : List (List Nat) := [[7, 25, 26],
    [6, 14, 29],
    [13, 19, 26],
    [7, 28, 31],
    [13, 16, 22],
    [15, 23, 25],
    [0, 16, 34],
    [7, 27, 34],
    [2, 7, 16],
    [7, 9, 16]]

theorem t107 : board.accepts grid128 (include_str "T107.txt") u107 = true := by native_decide

end Marks.N42
