import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: cd7198f93c416b79

namespace Marks.N42

def u068 : List (List Nat) := [[1, 13, 38],
    [7, 22, 30],
    [6, 14, 37],
    [0, 22, 26],
    [1, 4, 35],
    [0, 22, 23],
    [0, 8, 28],
    [2, 7, 24],
    [2, 15, 23],
    [0, 4, 6]]

theorem t068 : board.accepts grid128 (include_str "T068.txt") u068 = true := by native_decide

end Marks.N42
