import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: da572b7ff16c0168

namespace Marks.N42

def u083 : List (List Nat) := [[13, 22, 25],
    [0, 3, 31],
    [1, 19, 27],
    [8, 19, 29],
    [0, 23, 32],
    [2, 19, 23],
    [0, 5, 7],
    [8, 14, 19],
    [2, 9, 12],
    [1, 34, 41]]

theorem t083 : board.accepts grid128 (include_str "T083.txt") u083 = true := by native_decide

end Marks.N42
