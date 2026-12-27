import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 03277d434b2ea911

namespace Marks.N42

def u076 : List (List Nat) := [[13, 25, 26],
    [1, 21, 32],
    [0, 12, 14],
    [6, 16, 17],
    [1, 22, 24],
    [0, 19, 35],
    [1, 6, 28],
    [0, 24, 34],
    [6, 9, 16],
    [0, 2, 11]]

theorem t076 : board.accepts grid128 (include_str "T076.txt") u076 = true := by native_decide

end Marks.N42
