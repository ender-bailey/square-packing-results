import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ceab179a23b447ba

namespace Marks.N42

def u307 : List (List Nat) := [[6, 20, 35],
    [0, 13, 25],
    [0, 12, 29],
    [9, 15, 31],
    [0, 14, 17],
    [0, 5, 35],
    [0, 20, 42],
    [7, 11, 22],
    [0, 10, 20],
    [0, 23, 37],
    [0, 6, 9]]

theorem t307 : board.accepts grid128 (include_str "T307.txt") u307 = true := by native_decide

end Marks.N42
