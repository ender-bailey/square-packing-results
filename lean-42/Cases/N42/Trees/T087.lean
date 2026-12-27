import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 26097a7d801c90bc

namespace Marks.N42

def u087 : List (List Nat) := [[2, 19, 31],
    [8, 13, 35],
    [13, 23, 27],
    [6, 28, 37],
    [0, 1, 25],
    [1, 4, 20],
    [0, 4, 34],
    [2, 15, 42],
    [2, 7, 30],
    [1, 9, 33]]

theorem t087 : board.accepts grid128 (include_str "T087.txt") u087 = true := by native_decide

end Marks.N42
