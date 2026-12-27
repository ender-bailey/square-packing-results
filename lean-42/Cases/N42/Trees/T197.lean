import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c60536f5417f3588

namespace Marks.N42

def u197 : List (List Nat) := [[6, 15, 26],
    [1, 17, 31],
    [2, 16, 26],
    [6, 16, 37],
    [0, 9, 18],
    [9, 21, 26],
    [8, 21, 22],
    [1, 8, 37],
    [0, 2, 32],
    [2, 33, 37],
    [1, 7, 41]]

theorem t197 : board.accepts grid128 (include_str "T197.txt") u197 = true := by native_decide

end Marks.N42
