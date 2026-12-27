import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 40534726ae9f056d

namespace Marks.N42

def u321 : List (List Nat) := [[13, 29, 30],
    [13, 14, 30],
    [1, 19, 22],
    [9, 14, 25],
    [8, 13, 29],
    [6, 11, 33],
    [0, 23, 24],
    [0, 7, 18],
    [8, 13, 14],
    [1, 11, 32],
    [0, 23, 28]]

theorem t321 : board.accepts grid128 (include_str "T321.txt") u321 = true := by native_decide

end Marks.N42
