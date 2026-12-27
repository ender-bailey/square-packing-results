import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 4d2eb403f79c0a21

namespace Marks.N42

def u157 : List (List Nat) := [[6, 15, 18],
    [2, 13, 30],
    [13, 23, 28],
    [13, 16, 23],
    [2, 16, 38],
    [1, 14, 28],
    [1, 7, 10],
    [2, 22, 28],
    [6, 13, 29],
    [8, 14, 16],
    [0, 19, 39]]

theorem t157 : board.accepts grid128 (include_str "T157.txt") u157 = true := by native_decide

end Marks.N42
