import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ea9d3192f2189edf

namespace Marks.N42

def u035 : List (List Nat) := [[6, 19, 22],
    [0, 17, 18],
    [2, 31, 33],
    [1, 23, 38],
    [15, 23, 24],
    [2, 8, 38],
    [9, 14, 29],
    [7, 18, 33],
    [0, 1, 27]]

theorem t035 : board.accepts grid128 (include_str "T035.txt") u035 = true := by native_decide

end Marks.N42
