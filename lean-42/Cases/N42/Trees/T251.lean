import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d29962faea723b0d

namespace Marks.N42

def u251 : List (List Nat) := [[7, 25, 36],
    [2, 19, 30],
    [13, 21, 26],
    [8, 21, 27],
    [1, 25, 37],
    [1, 13, 14],
    [0, 25, 38],
    [8, 21, 29],
    [2, 35, 37],
    [2, 8, 24],
    [7, 9, 23]]

theorem t251 : board.accepts grid128 (include_str "T251.txt") u251 = true := by native_decide

end Marks.N42
