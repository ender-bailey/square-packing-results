import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 9aca367a5675de85

namespace Marks.N42

def u325 : List (List Nat) := [[0, 18, 30],
    [2, 26, 28],
    [8, 27, 30],
    [0, 22, 43],
    [0, 18, 38],
    [2, 14, 17],
    [0, 23, 36],
    [7, 16, 22],
    [13, 15, 21],
    [7, 16, 17],
    [1, 9, 41]]

theorem t325 : board.accepts grid128 (include_str "T325.txt") u325 = true := by native_decide

end Marks.N42
