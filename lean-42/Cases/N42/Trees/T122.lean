import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 44de73195465d91a

namespace Marks.N42

def u122 : List (List Nat) := [[13, 25, 30],
    [13, 22, 23],
    [13, 20, 28],
    [8, 22, 24],
    [14, 22, 29],
    [1, 9, 18],
    [0, 20, 33],
    [0, 36, 41],
    [7, 23, 24],
    [0, 8, 15]]

theorem t122 : board.accepts grid128 (include_str "T122.txt") u122 = true := by native_decide

end Marks.N42
