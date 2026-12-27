import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a1be91e3c9011ed3

namespace Marks.N42

def u037 : List (List Nat) := [[6, 23, 36],
    [7, 26, 36],
    [1, 22, 30],
    [0, 33, 38],
    [2, 28, 31],
    [1, 9, 20],
    [6, 7, 12],
    [1, 8, 10],
    [1, 27, 33],
    [0, 8, 21]]

theorem t037 : board.accepts grid128 (include_str "T037.txt") u037 = true := by native_decide

end Marks.N42
