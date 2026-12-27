import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d2843af6516016b9

namespace Marks.N42

def u356 : List (List Nat) := [[13, 15, 18],
    [8, 28, 31],
    [1, 19, 29],
    [0, 6, 31],
    [0, 12, 36],
    [14, 24, 25],
    [7, 30, 34],
    [6, 13, 20],
    [9, 13, 23],
    [0, 10, 37],
    [9, 15, 21]]

theorem t356 : board.accepts grid128 (include_str "T356.txt") u356 = true := by native_decide

end Marks.N42
