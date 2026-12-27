import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b9328b41b0e1f98c

namespace Marks.N42

def u108 : List (List Nat) := [[6, 18, 28],
    [2, 13, 27],
    [2, 25, 34],
    [0, 30, 38],
    [0, 4, 12],
    [0, 4, 15],
    [8, 23, 28],
    [2, 8, 28],
    [2, 9, 29],
    [2, 9, 28]]

theorem t108 : board.accepts grid128 (include_str "T108.txt") u108 = true := by native_decide

end Marks.N42
