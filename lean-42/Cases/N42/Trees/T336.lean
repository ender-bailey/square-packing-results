import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c734b0f85d766fe2

namespace Marks.N42

def u336 : List (List Nat) := [[8, 26, 28],
    [9, 19, 30],
    [2, 13, 32],
    [1, 16, 30],
    [19, 23, 24],
    [2, 13, 20],
    [7, 15, 37],
    [1, 16, 22],
    [2, 6, 27],
    [1, 2, 17],
    [0, 6, 33]]

theorem t336 : board.accepts grid128 (include_str "T336.txt") u336 = true := by native_decide

end Marks.N42
