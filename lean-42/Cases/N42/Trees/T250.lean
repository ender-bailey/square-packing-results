import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 05463f969e24f66f

namespace Marks.N42

def u250 : List (List Nat) := [[2, 19, 34],
    [2, 18, 34],
    [6, 10, 33],
    [6, 8, 32],
    [1, 27, 32],
    [8, 16, 19],
    [7, 16, 27],
    [0, 23, 41],
    [2, 13, 21],
    [1, 2, 37],
    [15, 16, 21]]

theorem t250 : board.accepts grid128 (include_str "T250.txt") u250 = true := by native_decide

end Marks.N42
