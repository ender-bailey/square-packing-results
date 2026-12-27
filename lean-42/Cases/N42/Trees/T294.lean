import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: dc06ac0f64de5d17

namespace Marks.N42

def u294 : List (List Nat) := [[1, 19, 31],
    [6, 24, 30],
    [8, 17, 27],
    [14, 16, 19],
    [0, 13, 17],
    [1, 10, 32],
    [9, 14, 28],
    [2, 23, 28],
    [2, 13, 42],
    [2, 3, 6],
    [0, 6, 14]]

theorem t294 : board.accepts grid128 (include_str "T294.txt") u294 = true := by native_decide

end Marks.N42
