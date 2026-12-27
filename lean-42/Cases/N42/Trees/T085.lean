import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 195b879cfaaf5f98

namespace Marks.N42

def u085 : List (List Nat) := [[19, 21, 25],
    [0, 1, 31],
    [0, 14, 44],
    [6, 19, 20],
    [0, 20, 29],
    [0, 17, 37],
    [0, 11, 16],
    [7, 8, 27],
    [2, 22, 23],
    [2, 9, 21]]

theorem t085 : board.accepts grid128 (include_str "T085.txt") u085 = true := by native_decide

end Marks.N42
