import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ad736c0f5b1af54f

namespace Marks.N42

def u164 : List (List Nat) := [[8, 22, 25],
    [1, 21, 31],
    [6, 10, 27],
    [0, 17, 43],
    [0, 24, 42],
    [1, 17, 34],
    [0, 5, 6],
    [0, 35, 36],
    [2, 9, 31],
    [0, 2, 27],
    [1, 6, 20]]

theorem t164 : board.accepts grid128 (include_str "T164.txt") u164 = true := by native_decide

end Marks.N42
