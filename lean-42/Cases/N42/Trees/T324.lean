import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 7d476cba08ecdf04

namespace Marks.N42

def u324 : List (List Nat) := [[2, 26, 31],
    [0, 18, 34],
    [0, 12, 42],
    [0, 21, 32],
    [6, 11, 23],
    [7, 29, 35],
    [0, 13, 44],
    [9, 14, 22],
    [13, 14, 24],
    [7, 14, 28],
    [2, 14, 33]]

theorem t324 : board.accepts grid128 (include_str "T324.txt") u324 = true := by native_decide

end Marks.N42
