import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ace8f19ba26c410b

namespace Marks.N42

def u328 : List (List Nat) := [[1, 19, 32],
    [8, 26, 27],
    [8, 26, 30],
    [14, 16, 29],
    [2, 22, 27],
    [0, 37, 43],
    [0, 13, 40],
    [7, 15, 27],
    [0, 23, 39],
    [2, 12, 17],
    [6, 13, 21]]

theorem t328 : board.accepts grid128 (include_str "T328.txt") u328 = true := by native_decide

end Marks.N42
