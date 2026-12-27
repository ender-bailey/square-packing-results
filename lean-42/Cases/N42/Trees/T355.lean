import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 5d77f238c6d19d4c

namespace Marks.N42

def u355 : List (List Nat) := [[8, 27, 31],
    [8, 25, 30],
    [0, 18, 31],
    [0, 12, 44],
    [1, 10, 29],
    [0, 23, 33],
    [2, 22, 30],
    [1, 10, 18],
    [0, 10, 22],
    [2, 24, 31],
    [9, 14, 21]]

theorem t355 : board.accepts grid128 (include_str "T355.txt") u355 = true := by native_decide

end Marks.N42
