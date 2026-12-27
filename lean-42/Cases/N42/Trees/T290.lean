import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6288996236214c3b

namespace Marks.N42

def u290 : List (List Nat) := [[6, 24, 34],
    [2, 12, 19],
    [0, 21, 31],
    [1, 10, 27],
    [0, 22, 30],
    [6, 10, 17],
    [2, 13, 37],
    [0, 42, 43],
    [1, 16, 21],
    [0, 6, 42]]

theorem t290 : board.accepts grid128 (include_str "T290.txt") u290 = true := by native_decide

end Marks.N42
