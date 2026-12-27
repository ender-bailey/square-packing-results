import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: db6a84f6e971872c

namespace Marks.N42

def u327 : List (List Nat) := [[6, 10, 26],
    [6, 25, 31],
    [9, 13, 18],
    [14, 21, 25],
    [8, 14, 27],
    [0, 13, 43],
    [2, 10, 31],
    [8, 14, 17],
    [7, 14, 16],
    [2, 6, 21],
    [0, 7, 11]]

theorem t327 : board.accepts grid128 (include_str "T327.txt") u327 = true := by native_decide

end Marks.N42
