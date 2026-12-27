import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d2190929c10c653b

namespace Marks.N42

def u220 : List (List Nat) := [[6, 21, 31],
    [1, 25, 28],
    [13, 19, 28],
    [1, 15, 26],
    [1, 23, 26],
    [0, 25, 31],
    [1, 4, 9],
    [1, 11, 18],
    [0, 11, 12],
    [2, 14, 37],
    [0, 2, 14]]

theorem t220 : board.accepts grid128 (include_str "T220.txt") u220 = true := by native_decide

end Marks.N42
