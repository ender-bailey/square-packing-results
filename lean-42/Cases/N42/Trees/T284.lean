import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: dccb6d0e058ee4c1

namespace Marks.N42

def u284 : List (List Nat) := [[7, 19, 36],
    [1, 12, 13],
    [0, 13, 26],
    [1, 20, 28],
    [1, 15, 43],
    [1, 8, 18],
    [2, 12, 42],
    [0, 10, 39],
    [1, 2, 30],
    [1, 2, 24]]

theorem t284 : board.accepts grid128 (include_str "T284.txt") u284 = true := by native_decide

end Marks.N42
