import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 5ae5407db01f336f

namespace Marks.N42

def u334 : List (List Nat) := [[1, 18, 27],
    [0, 12, 32],
    [0, 18, 44],
    [0, 5, 40],
    [1, 2, 32],
    [1, 16, 36],
    [2, 14, 29],
    [0, 20, 40],
    [2, 11, 18],
    [0, 36, 42],
    [2, 3, 13]]

theorem t334 : board.accepts grid128 (include_str "T334.txt") u334 = true := by native_decide

end Marks.N42
