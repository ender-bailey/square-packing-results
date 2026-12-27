import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 67ac5d9e6d451fb2

namespace Marks.N42

def u049 : List (List Nat) := [[8, 22, 31],
    [6, 18, 19],
    [7, 18, 31],
    [1, 12, 33],
    [0, 11, 30],
    [0, 1, 5],
    [8, 18, 23],
    [0, 24, 28],
    [0, 29, 37],
    [2, 9, 35]]

theorem t049 : board.accepts grid128 (include_str "T049.txt") u049 = true := by native_decide

end Marks.N42
