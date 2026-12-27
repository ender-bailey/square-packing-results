import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 7a0018801156cb70

namespace Marks.N42

def u217 : List (List Nat) := [[1, 19, 33],
    [13, 24, 29],
    [1, 14, 25],
    [1, 25, 34],
    [1, 21, 36],
    [1, 10, 22],
    [2, 10, 22],
    [7, 10, 30],
    [2, 8, 12],
    [0, 6, 23],
    [2, 21, 23]]

theorem t217 : board.accepts grid128 (include_str "T217.txt") u217 = true := by native_decide

end Marks.N42
