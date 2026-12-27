import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 79f7508eb6366132

namespace Marks.N42

def u050 : List (List Nat) := [[6, 28, 31],
    [6, 19, 24],
    [7, 20, 28],
    [0, 23, 38],
    [2, 18, 37],
    [0, 15, 40],
    [0, 33, 36],
    [0, 13, 42],
    [0, 3, 32],
    [9, 21, 23]]

theorem t050 : board.accepts grid128 (include_str "T050.txt") u050 = true := by native_decide

end Marks.N42
