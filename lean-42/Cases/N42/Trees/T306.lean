import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 92ea46edb4bb8e02

namespace Marks.N42

def u306 : List (List Nat) := [[6, 19, 37],
    [7, 16, 26],
    [9, 13, 20],
    [7, 31, 36],
    [2, 25, 30],
    [2, 12, 31],
    [2, 10, 33],
    [2, 11, 15],
    [1, 10, 15],
    [1, 2, 11],
    [7, 15, 16]]

theorem t306 : board.accepts grid128 (include_str "T306.txt") u306 = true := by native_decide

end Marks.N42
