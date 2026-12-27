import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6845b8a5e46640fa

namespace Marks.N42

def u194 : List (List Nat) := [[1, 18, 32],
    [7, 24, 26],
    [1, 12, 32],
    [0, 13, 30],
    [15, 19, 20],
    [6, 8, 27],
    [7, 19, 24],
    [2, 28, 38],
    [8, 16, 20],
    [0, 1, 42],
    [0, 34, 41]]

theorem t194 : board.accepts grid128 (include_str "T194.txt") u194 = true := by native_decide

end Marks.N42
