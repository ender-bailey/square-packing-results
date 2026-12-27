import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: bb0c84f12024ef2e

namespace Marks.N42

def u030 : List (List Nat) := [[13, 18, 27],
    [2, 22, 26],
    [0, 17, 27],
    [1, 3, 36],
    [0, 3, 43],
    [1, 4, 7],
    [1, 27, 34],
    [1, 9, 10],
    [7, 8, 35]]

theorem t030 : board.accepts grid128 (include_str "T030.txt") u030 = true := by native_decide

end Marks.N42
