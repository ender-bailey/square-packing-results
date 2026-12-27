import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 08b25bb25d6502ba

namespace Marks.N42

def u152 : List (List Nat) := [[13, 23, 25],
    [2, 27, 31],
    [6, 34, 36],
    [6, 9, 19],
    [0, 7, 32],
    [8, 17, 25],
    [2, 7, 31],
    [0, 14, 39],
    [1, 9, 11],
    [2, 3, 14],
    [0, 8, 9]]

theorem t152 : board.accepts grid128 (include_str "T152.txt") u152 = true := by native_decide

end Marks.N42
