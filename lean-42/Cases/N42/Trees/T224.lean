import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 8b3118d9cd066a61

namespace Marks.N42

def u224 : List (List Nat) := [[13, 21, 25],
    [13, 20, 22],
    [0, 12, 40],
    [2, 16, 31],
    [1, 17, 35],
    [2, 16, 20],
    [6, 16, 21],
    [6, 10, 11],
    [1, 4, 6],
    [0, 32, 41],
    [1, 7, 21]]

theorem t224 : board.accepts grid128 (include_str "T224.txt") u224 = true := by native_decide

end Marks.N42
