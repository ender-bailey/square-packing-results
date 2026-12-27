import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 13886b6263c055bc

namespace Marks.N42

def u128 : List (List Nat) := [[13, 19, 25],
    [8, 16, 31],
    [0, 16, 30],
    [7, 27, 29],
    [0, 4, 40],
    [1, 6, 29],
    [1, 24, 33],
    [7, 13, 23],
    [2, 12, 41],
    [2, 21, 22]]

theorem t128 : board.accepts grid128 (include_str "T128.txt") u128 = true := by native_decide

end Marks.N42
