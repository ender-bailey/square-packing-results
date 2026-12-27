import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 94ad1a87310fedef

namespace Marks.N42

def u298 : List (List Nat) := [[2, 13, 31],
    [6, 26, 33],
    [6, 20, 22],
    [14, 15, 28],
    [2, 22, 38],
    [8, 13, 16],
    [7, 16, 28],
    [9, 13, 15],
    [2, 22, 24],
    [0, 6, 28],
    [8, 14, 15]]

theorem t298 : board.accepts grid128 (include_str "T298.txt") u298 = true := by native_decide

end Marks.N42
