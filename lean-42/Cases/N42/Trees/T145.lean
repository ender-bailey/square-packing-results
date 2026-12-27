import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 8510ca928caf7d4e

namespace Marks.N42

def u145 : List (List Nat) := [[6, 14, 36],
    [13, 19, 29],
    [6, 16, 35],
    [2, 19, 28],
    [1, 29, 30],
    [2, 16, 27],
    [0, 16, 24],
    [1, 8, 42],
    [0, 36, 37],
    [2, 23, 41],
    [8, 9, 35]]

theorem t145 : board.accepts grid128 (include_str "T145.txt") u145 = true := by native_decide

end Marks.N42
