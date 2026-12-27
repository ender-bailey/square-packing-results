import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e387d7cdead5dc7f

namespace Marks.N42

def u329 : List (List Nat) := [[8, 25, 27],
    [19, 22, 24],
    [9, 13, 27],
    [6, 21, 24],
    [0, 5, 34],
    [2, 19, 42],
    [1, 36, 37],
    [6, 9, 29],
    [1, 16, 37],
    [0, 21, 22],
    [7, 30, 35]]

theorem t329 : board.accepts grid128 (include_str "T329.txt") u329 = true := by native_decide

end Marks.N42
