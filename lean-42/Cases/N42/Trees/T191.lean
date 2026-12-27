import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 026daf3ef8fc56ca

namespace Marks.N42

def u191 : List (List Nat) := [[2, 18, 19],
    [1, 12, 19],
    [6, 12, 20],
    [0, 28, 31],
    [20, 22, 24],
    [2, 18, 42],
    [7, 9, 31],
    [2, 16, 29],
    [2, 8, 36],
    [0, 2, 10],
    [0, 2, 13]]

theorem t191 : board.accepts grid128 (include_str "T191.txt") u191 = true := by native_decide

end Marks.N42
