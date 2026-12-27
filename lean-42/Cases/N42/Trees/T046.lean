import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a451a26ac088d26e

namespace Marks.N42

def u046 : List (List Nat) := [[7, 22, 34],
    [1, 27, 31],
    [8, 16, 27],
    [0, 10, 12],
    [15, 20, 29],
    [6, 29, 36],
    [0, 27, 32],
    [8, 21, 28],
    [0, 3, 37],
    [7, 8, 14]]

theorem t046 : board.accepts grid128 (include_str "T046.txt") u046 = true := by native_decide

end Marks.N42
