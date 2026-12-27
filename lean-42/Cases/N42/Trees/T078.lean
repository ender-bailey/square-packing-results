import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 1d48e285db60c6e3

namespace Marks.N42

def u078 : List (List Nat) := [[6, 14, 31],
    [2, 6, 36],
    [1, 14, 40],
    [6, 8, 37],
    [7, 10, 13],
    [7, 14, 18],
    [0, 15, 37],
    [0, 21, 24],
    [13, 14, 20],
    [2, 36, 37]]

theorem t078 : board.accepts grid128 (include_str "T078.txt") u078 = true := by native_decide

end Marks.N42
