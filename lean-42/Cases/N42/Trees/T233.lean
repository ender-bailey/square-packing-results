import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e353169964112ec3

namespace Marks.N42

def u233 : List (List Nat) := [[1, 26, 28],
    [6, 16, 27],
    [1, 17, 19],
    [0, 19, 23],
    [0, 9, 25],
    [0, 4, 36],
    [1, 14, 24],
    [0, 8, 32],
    [2, 7, 28],
    [7, 8, 28],
    [7, 14, 15]]

theorem t233 : board.accepts grid128 (include_str "T233.txt") u233 = true := by native_decide

end Marks.N42
