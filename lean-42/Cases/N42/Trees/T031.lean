import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 103767750e6344b3

namespace Marks.N42

def u031 : List (List Nat) := [[6, 29, 31],
    [2, 17, 32],
    [0, 30, 43],
    [0, 15, 28],
    [2, 12, 16],
    [1, 28, 29],
    [0, 2, 29],
    [2, 11, 30],
    [0, 35, 42]]

theorem t031 : board.accepts grid128 (include_str "T031.txt") u031 = true := by native_decide

end Marks.N42
