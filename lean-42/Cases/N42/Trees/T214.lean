import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2eca78c8500723e7

namespace Marks.N42

def u214 : List (List Nat) := [[8, 19, 25],
    [7, 20, 37],
    [1, 7, 31],
    [6, 12, 14],
    [2, 17, 20],
    [1, 24, 42],
    [7, 10, 19],
    [0, 19, 27],
    [2, 7, 27],
    [0, 33, 42],
    [1, 6, 7]]

theorem t214 : board.accepts grid128 (include_str "T214.txt") u214 = true := by native_decide

end Marks.N42
