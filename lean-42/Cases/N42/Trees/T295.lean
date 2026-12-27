import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 66bac064b046ef2d

namespace Marks.N42

def u295 : List (List Nat) := [[6, 25, 27],
    [0, 18, 36],
    [0, 18, 37],
    [1, 19, 41],
    [1, 11, 31],
    [14, 21, 29],
    [1, 16, 28],
    [0, 22, 40],
    [1, 37, 42],
    [2, 23, 29],
    [1, 2, 8]]

theorem t295 : board.accepts grid128 (include_str "T295.txt") u295 = true := by native_decide

end Marks.N42
