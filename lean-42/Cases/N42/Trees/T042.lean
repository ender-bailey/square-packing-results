import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 161ea6363ca84bec

namespace Marks.N42

def u042 : List (List Nat) := [[6, 25, 29],
    [6, 14, 18],
    [8, 13, 30],
    [7, 22, 24],
    [1, 30, 34],
    [0, 11, 32],
    [2, 9, 32],
    [7, 17, 23],
    [2, 21, 34],
    [7, 21, 23]]

theorem t042 : board.accepts grid128 (include_str "T042.txt") u042 = true := by native_decide

end Marks.N42
