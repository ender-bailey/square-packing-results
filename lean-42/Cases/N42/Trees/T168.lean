import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: bc6c4b759848aabf

namespace Marks.N42

def u168 : List (List Nat) := [[8, 18, 30],
    [0, 12, 28],
    [9, 20, 29],
    [8, 19, 27],
    [7, 10, 31],
    [1, 4, 19],
    [6, 34, 37],
    [1, 10, 19],
    [2, 12, 18],
    [2, 7, 38],
    [8, 9, 21]]

theorem t168 : board.accepts grid128 (include_str "T168.txt") u168 = true := by native_decide

end Marks.N42
