import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6cb776643247f6f9

namespace Marks.N42

def u148 : List (List Nat) := [[6, 14, 35],
    [0, 25, 40],
    [2, 16, 32],
    [7, 25, 31],
    [2, 15, 18],
    [1, 32, 37],
    [7, 18, 24],
    [0, 30, 36],
    [2, 16, 41],
    [0, 11, 13],
    [8, 16, 21]]

theorem t148 : board.accepts grid128 (include_str "T148.txt") u148 = true := by native_decide

end Marks.N42
