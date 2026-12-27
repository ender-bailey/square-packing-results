import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 1e8302e0d2434a96

namespace Marks.N42

def u317 : List (List Nat) := [[2, 19, 38],
    [0, 18, 42],
    [1, 16, 26],
    [8, 28, 29],
    [0, 10, 34],
    [8, 14, 30],
    [6, 11, 20],
    [8, 27, 35],
    [1, 11, 23],
    [7, 15, 19],
    [1, 2, 33]]

theorem t317 : board.accepts grid128 (include_str "T317.txt") u317 = true := by native_decide

end Marks.N42
