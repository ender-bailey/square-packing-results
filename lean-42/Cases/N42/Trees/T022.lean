import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ca64860a0d07d15c

namespace Marks.N42

def u022 : List (List Nat) := [[7, 22, 35],
    [1, 34, 36],
    [0, 4, 30],
    [7, 23, 27],
    [2, 10, 13],
    [2, 10, 15],
    [0, 31, 38],
    [7, 8, 11]]

theorem t022 : board.accepts grid128 (include_str "T022.txt") u022 = true := by native_decide

end Marks.N42
