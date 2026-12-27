import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ba15800a5596d2c6

namespace Marks.N42

def u169 : List (List Nat) := [[1, 13, 27],
    [0, 26, 31],
    [9, 26, 29],
    [13, 21, 28],
    [0, 38, 40],
    [0, 34, 43],
    [2, 19, 21],
    [2, 10, 24],
    [7, 13, 20],
    [6, 7, 19],
    [2, 8, 14]]

theorem t169 : board.accepts grid128 (include_str "T169.txt") u169 = true := by native_decide

end Marks.N42
