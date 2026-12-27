import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c1f6ff60999f5a82

namespace Marks.N42

def u240 : List (List Nat) := [[13, 21, 30],
    [8, 18, 31],
    [6, 14, 28],
    [1, 14, 29],
    [1, 23, 36],
    [0, 11, 25],
    [0, 8, 30],
    [0, 21, 36],
    [1, 12, 24],
    [0, 6, 41],
    [0, 8, 19]]

theorem t240 : board.accepts grid128 (include_str "T240.txt") u240 = true := by native_decide

end Marks.N42
