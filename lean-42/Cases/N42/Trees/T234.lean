import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 8aad1d3a897da3ad

namespace Marks.N42

def u234 : List (List Nat) := [[9, 19, 22],
    [1, 14, 27],
    [6, 15, 17],
    [7, 21, 30],
    [0, 15, 32],
    [0, 4, 35],
    [1, 12, 25],
    [2, 21, 27],
    [6, 8, 19],
    [0, 9, 23],
    [2, 7, 19]]

theorem t234 : board.accepts grid128 (include_str "T234.txt") u234 = true := by native_decide

end Marks.N42
