import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6b3964e013f3dad6

namespace Marks.N42

def u018 : List (List Nat) := [[8, 23, 35],
    [0, 19, 44],
    [6, 14, 16],
    [0, 8, 17],
    [1, 28, 33],
    [0, 9, 27],
    [7, 8, 36],
    [0, 2, 40]]

theorem t018 : board.accepts grid128 (include_str "T018.txt") u018 = true := by native_decide

end Marks.N42
