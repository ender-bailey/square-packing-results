import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a0959560cea12372

namespace Marks.N42

def u213 : List (List Nat) := [[6, 15, 35],
    [6, 24, 26],
    [7, 13, 27],
    [1, 4, 28],
    [0, 31, 32],
    [13, 19, 23],
    [0, 2, 19],
    [2, 24, 36],
    [2, 14, 19],
    [0, 21, 42],
    [0, 1, 9]]

theorem t213 : board.accepts grid128 (include_str "T213.txt") u213 = true := by native_decide

end Marks.N42
