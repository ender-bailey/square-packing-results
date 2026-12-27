import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 94965b6ada60d07d

namespace Marks.N42

def u025 : List (List Nat) := [[13, 18, 28],
    [0, 25, 43],
    [2, 14, 25],
    [6, 21, 28],
    [1, 11, 30],
    [1, 23, 41],
    [0, 1, 17],
    [0, 9, 11],
    [0, 1, 39]]

theorem t025 : board.accepts grid128 (include_str "T025.txt") u025 = true := by native_decide

end Marks.N42
