import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 3b30bb9e205bd0c0

namespace Marks.N42

def u230 : List (List Nat) := [[6, 28, 30],
    [1, 19, 43],
    [2, 19, 22],
    [2, 21, 25],
    [6, 15, 19],
    [0, 14, 43],
    [6, 13, 22],
    [0, 11, 28],
    [2, 15, 16],
    [7, 17, 20],
    [0, 8, 23]]

theorem t230 : board.accepts grid128 (include_str "T230.txt") u230 = true := by native_decide

end Marks.N42
