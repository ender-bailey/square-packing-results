import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 12ce70794f1873c2

namespace Marks.N42

def u322 : List (List Nat) := [[0, 18, 29],
    [1, 19, 37],
    [2, 24, 32],
    [2, 23, 32],
    [2, 13, 35],
    [1, 33, 42],
    [1, 18, 36],
    [0, 10, 28],
    [2, 23, 34],
    [7, 14, 37],
    [2, 24, 37]]

theorem t322 : board.accepts grid128 (include_str "T322.txt") u322 = true := by native_decide

end Marks.N42
