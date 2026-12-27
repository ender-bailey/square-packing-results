import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6757875b535d9376

namespace Marks.N42

def u222 : List (List Nat) := [[7, 21, 37],
    [0, 25, 42],
    [2, 17, 26],
    [1, 25, 36],
    [6, 28, 33],
    [1, 31, 34],
    [2, 11, 32],
    [1, 7, 34],
    [0, 15, 35],
    [2, 9, 16],
    [0, 1, 24]]

theorem t222 : board.accepts grid128 (include_str "T222.txt") u222 = true := by native_decide

end Marks.N42
