import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: eaeb1e4d2a3ed3db

namespace Marks.N42

def u200 : List (List Nat) := [[13, 19, 22],
    [6, 26, 36],
    [8, 13, 27],
    [1, 11, 36],
    [0, 5, 15],
    [8, 21, 24],
    [1, 30, 36],
    [0, 26, 37],
    [0, 24, 27],
    [0, 11, 35],
    [6, 7, 13]]

theorem t200 : board.accepts grid128 (include_str "T200.txt") u200 = true := by native_decide

end Marks.N42
