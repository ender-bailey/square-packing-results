import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 94dc0fbfa5c8947f

namespace Marks.N42

def u109 : List (List Nat) := [[13, 28, 30],
    [6, 17, 22],
    [0, 25, 30],
    [1, 15, 17],
    [0, 17, 34],
    [1, 21, 37],
    [0, 23, 26],
    [0, 24, 32],
    [9, 14, 35],
    [1, 8, 41]]

theorem t109 : board.accepts grid128 (include_str "T109.txt") u109 = true := by native_decide

end Marks.N42
