import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: deb844ce36dd21f0

namespace Marks.N42

def u218 : List (List Nat) := [[1, 20, 32],
    [13, 20, 29],
    [7, 19, 27],
    [0, 26, 30],
    [1, 18, 38],
    [1, 6, 18],
    [0, 16, 35],
    [1, 24, 36],
    [2, 13, 41],
    [0, 2, 28],
    [0, 2, 9]]

theorem t218 : board.accepts grid128 (include_str "T218.txt") u218 = true := by native_decide

end Marks.N42
