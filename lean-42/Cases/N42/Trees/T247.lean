import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: af7a3d6a9610a080

namespace Marks.N42

def u247 : List (List Nat) := [[13, 22, 26],
    [6, 29, 30],
    [0, 15, 26],
    [8, 16, 18],
    [8, 17, 18],
    [8, 17, 34],
    [1, 15, 28],
    [8, 16, 29],
    [1, 23, 24],
    [2, 6, 35],
    [6, 7, 15]]

theorem t247 : board.accepts grid128 (include_str "T247.txt") u247 = true := by native_decide

end Marks.N42
