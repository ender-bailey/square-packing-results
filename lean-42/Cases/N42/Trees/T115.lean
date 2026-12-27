import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 691c8a871c88d3e8

namespace Marks.N42

def u115 : List (List Nat) := [[13, 16, 25],
    [7, 26, 35],
    [7, 13, 34],
    [6, 33, 34],
    [2, 9, 26],
    [0, 27, 37],
    [2, 15, 28],
    [0, 4, 20],
    [2, 9, 18],
    [1, 2, 3]]

theorem t115 : board.accepts grid128 (include_str "T115.txt") u115 = true := by native_decide

end Marks.N42
