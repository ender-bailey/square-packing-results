import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c2302b949e5d0e52

namespace Marks.N42

def u309 : List (List Nat) := [[6, 23, 37],
    [2, 6, 31],
    [6, 20, 27],
    [13, 15, 20],
    [2, 22, 32],
    [2, 19, 37],
    [20, 22, 23],
    [1, 21, 24],
    [6, 13, 15],
    [9, 15, 22],
    [0, 7, 8]]

theorem t309 : board.accepts grid128 (include_str "T309.txt") u309 = true := by native_decide

end Marks.N42
