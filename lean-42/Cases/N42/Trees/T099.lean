import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c862e00fd92f7c25

namespace Marks.N42

def u099 : List (List Nat) := [[13, 17, 25],
    [13, 16, 29],
    [0, 31, 36],
    [0, 31, 40],
    [8, 15, 25],
    [7, 24, 28],
    [2, 14, 22],
    [8, 10, 20],
    [9, 14, 23],
    [2, 11, 35]]

theorem t099 : board.accepts grid128 (include_str "T099.txt") u099 = true := by native_decide

end Marks.N42
