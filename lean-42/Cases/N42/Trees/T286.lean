import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 9625bc6f56e66663

namespace Marks.N42

def u286 : List (List Nat) := [[6, 21, 35],
    [2, 6, 25],
    [14, 17, 20],
    [0, 23, 25],
    [0, 10, 25],
    [0, 13, 28],
    [0, 6, 17],
    [8, 15, 17],
    [0, 6, 15],
    [1, 8, 20]]

theorem t286 : board.accepts grid128 (include_str "T286.txt") u286 = true := by native_decide

end Marks.N42
