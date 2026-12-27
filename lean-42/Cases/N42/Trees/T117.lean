import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a14789f0d693c4e5

namespace Marks.N42

def u117 : List (List Nat) := [[2, 19, 25],
    [7, 26, 30],
    [13, 22, 24],
    [6, 8, 28],
    [1, 8, 43],
    [8, 20, 24],
    [7, 10, 28],
    [2, 29, 30],
    [2, 9, 27],
    [0, 1, 16]]

theorem t117 : board.accepts grid128 (include_str "T117.txt") u117 = true := by native_decide

end Marks.N42
