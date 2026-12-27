import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 8919d7994eb65bdb

namespace Marks.N42

def u305 : List (List Nat) := [[2, 25, 26],
    [6, 12, 21],
    [2, 20, 30],
    [2, 24, 26],
    [9, 13, 17],
    [9, 13, 35],
    [1, 36, 42],
    [6, 12, 13],
    [1, 3, 10],
    [7, 16, 35],
    [2, 6, 7]]

theorem t305 : board.accepts grid128 (include_str "T305.txt") u305 = true := by native_decide

end Marks.N42
