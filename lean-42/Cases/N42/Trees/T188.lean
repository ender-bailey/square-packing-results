import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ac23b827d0b0d22e

namespace Marks.N42

def u188 : List (List Nat) := [[6, 31, 36],
    [7, 26, 27],
    [1, 24, 35],
    [7, 20, 30],
    [0, 30, 32],
    [7, 21, 25],
    [0, 11, 18],
    [2, 7, 29],
    [2, 28, 37],
    [0, 2, 15],
    [2, 14, 41]]

theorem t188 : board.accepts grid128 (include_str "T188.txt") u188 = true := by native_decide

end Marks.N42
