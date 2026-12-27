import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 3392c53580e44fd3

namespace Marks.N42

def u332 : List (List Nat) := [[6, 19, 28],
    [2, 26, 38],
    [0, 14, 25],
    [1, 3, 25],
    [2, 13, 17],
    [8, 10, 28],
    [0, 6, 30],
    [6, 11, 35],
    [2, 26, 35],
    [1, 3, 14],
    [0, 14, 16]]

theorem t332 : board.accepts grid128 (include_str "T332.txt") u332 = true := by native_decide

end Marks.N42
