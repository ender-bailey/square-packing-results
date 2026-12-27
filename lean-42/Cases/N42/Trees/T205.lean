import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b79ac7cdd89f9adf

namespace Marks.N42

def u205 : List (List Nat) := [[9, 19, 28],
    [1, 26, 29],
    [13, 16, 17],
    [8, 20, 22],
    [13, 14, 15],
    [2, 12, 15],
    [0, 16, 39],
    [1, 14, 21],
    [2, 8, 25],
    [0, 1, 37],
    [2, 9, 14]]

theorem t205 : board.accepts grid128 (include_str "T205.txt") u205 = true := by native_decide

end Marks.N42
