import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: dbdfaa668a444bcd

namespace Marks.N42

def u243 : List (List Nat) := [[13, 14, 26],
    [6, 16, 32],
    [1, 14, 36],
    [0, 26, 42],
    [7, 28, 30],
    [2, 32, 37],
    [1, 6, 22],
    [0, 31, 37],
    [2, 9, 34],
    [15, 21, 24],
    [7, 8, 15]]

theorem t243 : board.accepts grid128 (include_str "T243.txt") u243 = true := by native_decide

end Marks.N42
