import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ff2dc19e8f1da1cb

namespace Marks.N42

def u179 : List (List Nat) := [[0, 16, 31],
    [0, 16, 18],
    [1, 3, 31],
    [6, 8, 36],
    [0, 15, 36],
    [8, 16, 30],
    [2, 11, 31],
    [2, 18, 25],
    [14, 21, 23],
    [0, 3, 35],
    [2, 7, 13]]

theorem t179 : board.accepts grid128 (include_str "T179.txt") u179 = true := by native_decide

end Marks.N42
