import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 617dfda98e4d0588

namespace Marks.N42

def u351 : List (List Nat) := [[8, 13, 25],
    [0, 13, 31],
    [1, 16, 32],
    [1, 11, 22],
    [0, 18, 23],
    [0, 12, 18],
    [1, 17, 41],
    [2, 6, 28],
    [14, 15, 20],
    [9, 13, 14],
    [7, 34, 35]]

theorem t351 : board.accepts grid128 (include_str "T351.txt") u351 = true := by native_decide

end Marks.N42
