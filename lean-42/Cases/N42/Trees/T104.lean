import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a183422cf36b33d2

namespace Marks.N42

def u104 : List (List Nat) := [[13, 18, 22],
    [13, 17, 22],
    [2, 21, 32],
    [1, 17, 36],
    [0, 8, 12],
    [0, 12, 13],
    [1, 21, 42],
    [2, 8, 29],
    [7, 10, 20],
    [2, 8, 20]]

theorem t104 : board.accepts grid128 (include_str "T104.txt") u104 = true := by native_decide

end Marks.N42
