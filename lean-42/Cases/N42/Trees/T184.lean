import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b7cbbccaca987112

namespace Marks.N42

def u184 : List (List Nat) := [[2, 13, 36],
    [6, 11, 25],
    [13, 24, 28],
    [8, 15, 26],
    [7, 16, 18],
    [1, 23, 27],
    [0, 27, 41],
    [0, 9, 17],
    [0, 3, 29],
    [0, 15, 20],
    [1, 7, 15]]

theorem t184 : board.accepts grid128 (include_str "T184.txt") u184 = true := by native_decide

end Marks.N42
