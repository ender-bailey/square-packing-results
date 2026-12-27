import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 820b6fb9120a7a3f

namespace Marks.N42

def u131 : List (List Nat) := [[8, 18, 35],
    [6, 22, 27],
    [0, 26, 38],
    [15, 21, 25],
    [2, 19, 33],
    [0, 8, 43],
    [13, 14, 23],
    [0, 35, 37],
    [0, 8, 16],
    [6, 11, 13]]

theorem t131 : board.accepts grid128 (include_str "T131.txt") u131 = true := by native_decide

end Marks.N42
