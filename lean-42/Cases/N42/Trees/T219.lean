import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 4b0ff72bbffa934f

namespace Marks.N42

def u219 : List (List Nat) := [[13, 14, 18],
    [1, 22, 31],
    [9, 22, 27],
    [1, 27, 38],
    [1, 30, 32],
    [0, 15, 17],
    [7, 8, 25],
    [1, 3, 37],
    [0, 20, 24],
    [1, 12, 18],
    [0, 1, 11]]

theorem t219 : board.accepts grid128 (include_str "T219.txt") u219 = true := by native_decide

end Marks.N42
