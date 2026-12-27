import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 57a92f4a120f8ea4

namespace Marks.N42

def u248 : List (List Nat) := [[7, 23, 35],
    [7, 18, 30],
    [0, 14, 34],
    [2, 13, 33],
    [1, 29, 38],
    [14, 16, 20],
    [0, 19, 41],
    [2, 16, 42],
    [2, 30, 31],
    [8, 21, 23],
    [2, 21, 24]]

theorem t248 : board.accepts grid128 (include_str "T248.txt") u248 = true := by native_decide

end Marks.N42
