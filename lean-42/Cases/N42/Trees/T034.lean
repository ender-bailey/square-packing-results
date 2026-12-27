import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 91546ca2d19985cf

namespace Marks.N42

def u034 : List (List Nat) := [[13, 17, 31],
    [1, 21, 38],
    [2, 8, 31],
    [8, 20, 23],
    [0, 1, 32],
    [6, 7, 28],
    [8, 9, 19],
    [0, 2, 34],
    [0, 6, 20]]

theorem t034 : board.accepts grid128 (include_str "T034.txt") u034 = true := by native_decide

end Marks.N42
