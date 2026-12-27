import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 792fa59ac6b92c76

namespace Marks.N42

def u161 : List (List Nat) := [[7, 19, 31],
    [7, 18, 29],
    [6, 17, 18],
    [2, 8, 26],
    [8, 14, 25],
    [0, 17, 20],
    [1, 9, 17],
    [1, 24, 37],
    [1, 7, 32],
    [0, 1, 19],
    [1, 7, 8]]

theorem t161 : board.accepts grid128 (include_str "T161.txt") u161 = true := by native_decide

end Marks.N42
