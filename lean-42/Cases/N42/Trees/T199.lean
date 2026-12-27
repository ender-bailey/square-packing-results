import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b6eeb48f883f7270

namespace Marks.N42

def u199 : List (List Nat) := [[1, 12, 26],
    [6, 17, 37],
    [0, 2, 31],
    [2, 15, 31],
    [2, 17, 28],
    [1, 6, 17],
    [0, 16, 33],
    [15, 16, 20],
    [2, 11, 37],
    [2, 31, 35],
    [1, 9, 13]]

theorem t199 : board.accepts grid128 (include_str "T199.txt") u199 = true := by native_decide

end Marks.N42
