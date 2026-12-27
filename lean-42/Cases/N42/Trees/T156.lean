import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 96391bce3fdf689c

namespace Marks.N42

def u156 : List (List Nat) := [[1, 13, 34],
    [9, 20, 27],
    [14, 24, 29],
    [1, 20, 38],
    [1, 24, 28],
    [1, 22, 34],
    [13, 21, 27],
    [1, 14, 35],
    [2, 7, 12],
    [6, 33, 37],
    [1, 6, 8]]

theorem t156 : board.accepts grid128 (include_str "T156.txt") u156 = true := by native_decide

end Marks.N42
