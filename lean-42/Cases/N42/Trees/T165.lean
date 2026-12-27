import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 89dc8bd8e754cd17

namespace Marks.N42

def u165 : List (List Nat) := [[6, 18, 24],
    [2, 14, 31],
    [0, 12, 16],
    [2, 27, 32],
    [6, 10, 22],
    [2, 15, 17],
    [1, 33, 36],
    [15, 20, 22],
    [7, 13, 35],
    [1, 31, 38],
    [0, 1, 2]]

theorem t165 : board.accepts grid128 (include_str "T165.txt") u165 = true := by native_decide

end Marks.N42
