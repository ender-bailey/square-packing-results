import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d5bf0b6f90a26cee

namespace Marks.N42

def u127 : List (List Nat) := [[8, 19, 31],
    [1, 25, 42],
    [2, 12, 27],
    [1, 27, 30],
    [6, 14, 19],
    [0, 3, 26],
    [0, 11, 22],
    [1, 3, 42],
    [2, 11, 33],
    [1, 6, 9]]

theorem t127 : board.accepts grid128 (include_str "T127.txt") u127 = true := by native_decide

end Marks.N42
