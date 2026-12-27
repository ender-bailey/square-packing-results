import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: fa835f8ad938c27b

namespace Marks.N42

def u216 : List (List Nat) := [[0, 19, 31],
    [13, 15, 17],
    [0, 11, 31],
    [8, 19, 28],
    [13, 20, 21],
    [1, 6, 36],
    [8, 16, 25],
    [2, 8, 17],
    [8, 16, 23],
    [1, 2, 10],
    [2, 21, 35]]

theorem t216 : board.accepts grid128 (include_str "T216.txt") u216 = true := by native_decide

end Marks.N42
