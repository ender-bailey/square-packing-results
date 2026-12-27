import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2ebc2a924c6b532d

namespace Marks.N42

def u292 : List (List Nat) := [[8, 25, 35],
    [6, 12, 22],
    [1, 21, 25],
    [2, 14, 32],
    [14, 23, 28],
    [0, 12, 38],
    [7, 20, 22],
    [1, 15, 42],
    [1, 3, 13],
    [1, 8, 35]]

theorem t292 : board.accepts grid128 (include_str "T292.txt") u292 = true := by native_decide

end Marks.N42
