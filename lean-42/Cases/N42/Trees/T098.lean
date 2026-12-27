import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 8f1f70d8a3460d35

namespace Marks.N42

def u098 : List (List Nat) := [[6, 18, 35],
    [2, 6, 32],
    [7, 18, 27],
    [6, 29, 35],
    [13, 21, 24],
    [0, 2, 36],
    [0, 16, 41],
    [15, 22, 28],
    [2, 6, 11],
    [2, 30, 35]]

theorem t098 : board.accepts grid128 (include_str "T098.txt") u098 = true := by native_decide

end Marks.N42
