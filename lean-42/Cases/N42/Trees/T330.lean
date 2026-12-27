import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 8ef50b5be9a22dea

namespace Marks.N42

def u330 : List (List Nat) := [[6, 19, 26],
    [8, 17, 30],
    [14, 22, 30],
    [9, 19, 29],
    [1, 19, 42],
    [2, 12, 14],
    [2, 20, 29],
    [8, 9, 13],
    [2, 23, 31],
    [0, 13, 16],
    [2, 6, 9]]

theorem t330 : board.accepts grid128 (include_str "T330.txt") u330 = true := by native_decide

end Marks.N42
