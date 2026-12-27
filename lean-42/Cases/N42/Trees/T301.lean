import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 913f2ea2fb6d6ef4

namespace Marks.N42

def u301 : List (List Nat) := [[6, 24, 36],
    [2, 14, 27],
    [0, 18, 39],
    [2, 20, 31],
    [2, 6, 30],
    [7, 16, 25],
    [8, 13, 23],
    [1, 32, 41],
    [0, 14, 22],
    [2, 11, 16],
    [6, 13, 14]]

theorem t301 : board.accepts grid128 (include_str "T301.txt") u301 = true := by native_decide

end Marks.N42
