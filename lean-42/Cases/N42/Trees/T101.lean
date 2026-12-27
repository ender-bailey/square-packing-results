import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d35a00a42495f3a2

namespace Marks.N42

def u101 : List (List Nat) := [[13, 16, 30],
    [1, 18, 42],
    [0, 26, 43],
    [2, 6, 29],
    [1, 4, 41],
    [1, 9, 30],
    [6, 9, 23],
    [0, 7, 36],
    [0, 11, 20],
    [0, 3, 7]]

theorem t101 : board.accepts grid128 (include_str "T101.txt") u101 = true := by native_decide

end Marks.N42
