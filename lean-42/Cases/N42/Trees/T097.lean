import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 3bb535d8f15b64ce

namespace Marks.N42

def u097 : List (List Nat) := [[13, 18, 20],
    [8, 20, 31],
    [1, 6, 12],
    [2, 18, 38],
    [1, 12, 23],
    [2, 18, 24],
    [14, 23, 29],
    [0, 9, 22],
    [0, 20, 28],
    [2, 17, 35]]

theorem t097 : board.accepts grid128 (include_str "T097.txt") u097 = true := by native_decide

end Marks.N42
