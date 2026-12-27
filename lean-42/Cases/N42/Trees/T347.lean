import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: dcfe45b935c27822

namespace Marks.N42

def u347 : List (List Nat) := [[2, 13, 38],
    [8, 17, 35],
    [0, 12, 27],
    [1, 10, 33],
    [8, 10, 27],
    [1, 16, 17],
    [1, 3, 22],
    [1, 16, 23],
    [2, 14, 20],
    [14, 15, 23],
    [7, 35, 36]]

theorem t347 : board.accepts grid128 (include_str "T347.txt") u347 = true := by native_decide

end Marks.N42
