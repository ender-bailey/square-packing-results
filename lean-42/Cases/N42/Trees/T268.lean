import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 5d36b47eab7f6d8b

namespace Marks.N42

def u268 : List (List Nat) := [[8, 24, 34],
    [9, 14, 30],
    [8, 14, 29],
    [1, 3, 23],
    [0, 10, 23],
    [7, 13, 14]]

theorem t268 : board.accepts grid128 (include_str "T268.txt") u268 = true := by native_decide

end Marks.N42
