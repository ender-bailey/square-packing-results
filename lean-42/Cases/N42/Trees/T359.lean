import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 58ddf32241e2a146

namespace Marks.N42

def u359 : List (List Nat) := [[9, 19, 35],
    [7, 29, 31],
    [6, 10, 28],
    [2, 13, 19],
    [9, 14, 24],
    [0, 22, 36],
    [1, 16, 24],
    [1, 8, 29],
    [1, 18, 24],
    [1, 9, 35],
    [2, 23, 37]]

theorem t359 : board.accepts grid128 (include_str "T359.txt") u359 = true := by native_decide

end Marks.N42
