import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e15dce30a7aa8a5d

namespace Marks.N42

def u349 : List (List Nat) := [[2, 12, 26],
    [2, 12, 34],
    [6, 20, 29],
    [7, 14, 25],
    [6, 11, 26],
    [1, 19, 20],
    [1, 11, 37],
    [1, 35, 38],
    [0, 6, 43],
    [2, 10, 35],
    [0, 21, 23]]

theorem t349 : board.accepts grid128 (include_str "T349.txt") u349 = true := by native_decide

end Marks.N42
