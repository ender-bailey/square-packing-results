import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c8410c38f8b9b8c0

namespace Marks.N42

def u073 : List (List Nat) := [[13, 20, 31],
    [14, 15, 25],
    [1, 12, 22],
    [8, 15, 31],
    [6, 21, 23],
    [1, 7, 27],
    [8, 15, 30],
    [0, 9, 28],
    [2, 24, 41],
    [0, 11, 33]]

theorem t073 : board.accepts grid128 (include_str "T073.txt") u073 = true := by native_decide

end Marks.N42
