import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d33a5f87f6a4607a

namespace Marks.N42

def u130 : List (List Nat) := [[1, 26, 38],
    [7, 25, 27],
    [0, 16, 32],
    [0, 25, 36],
    [1, 13, 16],
    [1, 14, 16],
    [0, 10, 14],
    [1, 32, 42],
    [7, 24, 29],
    [1, 14, 15]]

theorem t130 : board.accepts grid128 (include_str "T130.txt") u130 = true := by native_decide

end Marks.N42
