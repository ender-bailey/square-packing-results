import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: eb2196e78c5b84d7

namespace Marks.N42

def u061 : List (List Nat) := [[7, 26, 31],
    [6, 18, 26],
    [14, 23, 25],
    [0, 2, 38],
    [1, 3, 32],
    [2, 8, 27],
    [0, 34, 37],
    [2, 8, 22],
    [2, 30, 36],
    [6, 7, 16]]

theorem t061 : board.accepts grid128 (include_str "T061.txt") u061 = true := by native_decide

end Marks.N42
