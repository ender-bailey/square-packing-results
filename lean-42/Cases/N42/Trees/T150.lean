import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0aff8f95930956f3

namespace Marks.N42

def u150 : List (List Nat) := [[6, 27, 36],
    [13, 22, 29],
    [8, 20, 30],
    [7, 24, 33],
    [0, 10, 42],
    [1, 17, 18],
    [1, 6, 41],
    [2, 18, 23],
    [1, 8, 40],
    [2, 11, 23],
    [6, 7, 35]]

theorem t150 : board.accepts grid128 (include_str "T150.txt") u150 = true := by native_decide

end Marks.N42
