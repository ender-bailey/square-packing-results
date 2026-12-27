import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 580ce11446f75161

namespace Marks.N42

def u106 : List (List Nat) := [[7, 24, 36],
    [7, 23, 31],
    [8, 24, 26],
    [0, 9, 32],
    [0, 4, 27],
    [0, 16, 17],
    [0, 8, 37],
    [0, 2, 17],
    [0, 34, 42],
    [6, 8, 9]]

theorem t106 : board.accepts grid128 (include_str "T106.txt") u106 = true := by native_decide

end Marks.N42
