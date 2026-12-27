import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 1292273bb7b57821

namespace Marks.N42

def u052 : List (List Nat) := [[13, 25, 27],
    [0, 4, 25],
    [15, 22, 25],
    [0, 38, 42],
    [1, 17, 38],
    [1, 16, 42],
    [2, 17, 34],
    [2, 15, 37],
    [2, 34, 37],
    [0, 34, 40]]

theorem t052 : board.accepts grid128 (include_str "T052.txt") u052 = true := by native_decide

end Marks.N42
