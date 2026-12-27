import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2af2b2bfcaee287f

namespace Marks.N42

def u124 : List (List Nat) := [[6, 20, 37],
    [1, 26, 27],
    [1, 9, 31],
    [1, 13, 28],
    [0, 30, 40],
    [7, 24, 25],
    [1, 23, 42],
    [2, 17, 24],
    [9, 14, 16],
    [9, 21, 29]]

theorem t124 : board.accepts grid128 (include_str "T124.txt") u124 = true := by native_decide

end Marks.N42
