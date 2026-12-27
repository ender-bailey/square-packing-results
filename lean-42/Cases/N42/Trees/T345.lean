import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 23151f2b0573c7b9

namespace Marks.N42

def u345 : List (List Nat) := [[2, 13, 25],
    [6, 12, 34],
    [6, 21, 27],
    [8, 13, 20],
    [6, 23, 28],
    [14, 22, 28],
    [14, 15, 22],
    [9, 15, 25],
    [2, 12, 29],
    [8, 9, 17],
    [6, 11, 32]]

theorem t345 : board.accepts grid128 (include_str "T345.txt") u345 = true := by native_decide

end Marks.N42
