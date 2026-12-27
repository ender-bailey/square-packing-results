import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 40d02a74a1999ee4

namespace Marks.N42

def u232 : List (List Nat) := [[1, 25, 40],
    [6, 18, 23],
    [6, 7, 31],
    [6, 14, 27],
    [0, 1, 38],
    [1, 21, 27],
    [0, 4, 19],
    [0, 8, 40],
    [7, 23, 28],
    [0, 1, 28],
    [2, 9, 42]]

theorem t232 : board.accepts grid128 (include_str "T232.txt") u232 = true := by native_decide

end Marks.N42
