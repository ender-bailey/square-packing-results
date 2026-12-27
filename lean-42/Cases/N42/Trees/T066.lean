import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b496f0ecdc0019b0

namespace Marks.N42

def u066 : List (List Nat) := [[13, 18, 26],
    [6, 9, 38],
    [0, 13, 18],
    [1, 12, 41],
    [7, 16, 34],
    [0, 11, 27],
    [1, 21, 28],
    [6, 8, 22],
    [7, 13, 16],
    [0, 2, 21]]

theorem t066 : board.accepts grid128 (include_str "T066.txt") u066 = true := by native_decide

end Marks.N42
