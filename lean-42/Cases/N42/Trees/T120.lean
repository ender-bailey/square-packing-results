import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: fa7b5c26543951b3

namespace Marks.N42

def u120 : List (List Nat) := [[0, 19, 25],
    [6, 17, 26],
    [6, 30, 35],
    [1, 17, 42],
    [0, 10, 43],
    [1, 30, 38],
    [2, 12, 30],
    [0, 1, 10],
    [1, 11, 12],
    [6, 7, 11]]

theorem t120 : board.accepts grid128 (include_str "T120.txt") u120 = true := by native_decide

end Marks.N42
