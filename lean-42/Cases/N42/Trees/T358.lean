import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d513b810b9ee44a3

namespace Marks.N42

def u358 : List (List Nat) := [[14, 17, 27],
    [6, 19, 30],
    [1, 20, 25],
    [2, 25, 33],
    [0, 23, 43],
    [0, 10, 29],
    [2, 20, 28],
    [1, 10, 17],
    [2, 22, 35],
    [1, 35, 41],
    [1, 2, 15]]

theorem t358 : board.accepts grid128 (include_str "T358.txt") u358 = true := by native_decide

end Marks.N42
