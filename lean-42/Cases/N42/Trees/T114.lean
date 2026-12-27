import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ebacd88e8e7e2fed

namespace Marks.N42

def u114 : List (List Nat) := [[7, 21, 35],
    [2, 28, 32],
    [9, 21, 31],
    [1, 12, 43],
    [15, 16, 28],
    [8, 20, 28],
    [1, 7, 40],
    [0, 36, 40],
    [8, 9, 30],
    [0, 2, 4]]

theorem t114 : board.accepts grid128 (include_str "T114.txt") u114 = true := by native_decide

end Marks.N42
