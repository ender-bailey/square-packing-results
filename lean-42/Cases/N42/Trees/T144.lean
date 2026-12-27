import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 23a3526edb53730e

namespace Marks.N42

def u144 : List (List Nat) := [[14, 16, 27],
    [0, 20, 32],
    [0, 17, 38],
    [0, 16, 27],
    [1, 24, 27],
    [0, 11, 36],
    [1, 7, 26],
    [6, 13, 35],
    [7, 8, 37],
    [0, 11, 23],
    [7, 9, 10]]

theorem t144 : board.accepts grid128 (include_str "T144.txt") u144 = true := by native_decide

end Marks.N42
