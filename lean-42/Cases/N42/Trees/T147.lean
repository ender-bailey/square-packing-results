import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 9c92089d05be4c1b

namespace Marks.N42

def u147 : List (List Nat) := [[2, 18, 32],
    [2, 14, 38],
    [0, 19, 30],
    [14, 15, 29],
    [0, 16, 43],
    [7, 17, 37],
    [0, 28, 37],
    [1, 13, 35],
    [2, 8, 42],
    [0, 15, 21],
    [0, 1, 3]]

theorem t147 : board.accepts grid128 (include_str "T147.txt") u147 = true := by native_decide

end Marks.N42
