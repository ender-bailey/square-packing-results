import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 65839bb509aeae04

namespace Marks.N42

def u296 : List (List Nat) := [[6, 24, 37],
    [8, 27, 29],
    [2, 6, 19],
    [1, 32, 36],
    [0, 4, 44],
    [8, 10, 13],
    [2, 12, 25],
    [1, 16, 20],
    [2, 24, 25],
    [0, 6, 24]]

theorem t296 : board.accepts grid128 (include_str "T296.txt") u296 = true := by native_decide

end Marks.N42
