import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 7f42fd4ff8d53456

namespace Marks.N42

def u054 : List (List Nat) := [[13, 14, 31],
    [8, 18, 28],
    [1, 14, 33],
    [1, 11, 40],
    [1, 23, 32],
    [0, 1, 36],
    [1, 23, 34],
    [1, 37, 41],
    [2, 36, 38],
    [1, 8, 9]]

theorem t054 : board.accepts grid128 (include_str "T054.txt") u054 = true := by native_decide

end Marks.N42
