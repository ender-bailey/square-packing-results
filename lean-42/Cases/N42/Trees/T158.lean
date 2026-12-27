import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: adb5787100642620

namespace Marks.N42

def u158 : List (List Nat) := [[1, 13, 25],
    [13, 23, 24],
    [7, 8, 31],
    [1, 25, 30],
    [1, 28, 38],
    [0, 1, 43],
    [2, 15, 30],
    [0, 7, 22],
    [1, 3, 15],
    [0, 28, 41],
    [0, 2, 35]]

theorem t158 : board.accepts grid128 (include_str "T158.txt") u158 = true := by native_decide

end Marks.N42
