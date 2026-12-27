import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0950a87981ecec30

namespace Marks.N42

def u260 : List (List Nat) := [[6, 26, 35],
    [1, 13, 32],
    [6, 16, 28],
    [8, 16, 36],
    [0, 15, 43],
    [8, 22, 29],
    [0, 14, 35],
    [7, 15, 36],
    [7, 8, 17],
    [2, 17, 33],
    [2, 8, 33]]

theorem t260 : board.accepts grid128 (include_str "T260.txt") u260 = true := by native_decide

end Marks.N42
