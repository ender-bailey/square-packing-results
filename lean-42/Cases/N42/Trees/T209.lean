import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 891f62da489aecb8

namespace Marks.N42

def u209 : List (List Nat) := [[6, 31, 34],
    [6, 28, 36],
    [6, 17, 32],
    [2, 18, 22],
    [8, 15, 34],
    [6, 11, 16],
    [0, 10, 32],
    [1, 11, 15],
    [7, 15, 29],
    [15, 21, 28],
    [0, 1, 21]]

theorem t209 : board.accepts grid128 (include_str "T209.txt") u209 = true := by native_decide

end Marks.N42
