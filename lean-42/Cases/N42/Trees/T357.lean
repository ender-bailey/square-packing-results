import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6353d505c1453037

namespace Marks.N42

def u357 : List (List Nat) := [[19, 20, 25],
    [0, 18, 26],
    [6, 10, 38],
    [6, 13, 27],
    [6, 11, 36],
    [14, 21, 28],
    [7, 16, 20],
    [0, 21, 29],
    [0, 13, 14],
    [14, 20, 24],
    [0, 21, 35]]

theorem t357 : board.accepts grid128 (include_str "T357.txt") u357 = true := by native_decide

end Marks.N42
