import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 31075ac04a9a3d5b

namespace Marks.N42

def u112 : List (List Nat) := [[13, 15, 25],
    [6, 13, 36],
    [2, 6, 38],
    [6, 17, 19],
    [9, 20, 24],
    [0, 15, 41],
    [6, 7, 17],
    [1, 24, 34],
    [2, 9, 36],
    [7, 11, 14]]

theorem t112 : board.accepts grid128 (include_str "T112.txt") u112 = true := by native_decide

end Marks.N42
