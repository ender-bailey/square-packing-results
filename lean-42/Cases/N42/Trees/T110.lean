import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 060c89ae7480bdfb

namespace Marks.N42

def u110 : List (List Nat) := [[13, 15, 30],
    [2, 19, 26],
    [2, 30, 32],
    [0, 12, 31],
    [8, 24, 25],
    [1, 14, 42],
    [0, 14, 41],
    [9, 15, 20],
    [7, 20, 24],
    [2, 9, 10]]

theorem t110 : board.accepts grid128 (include_str "T110.txt") u110 = true := by native_decide

end Marks.N42
