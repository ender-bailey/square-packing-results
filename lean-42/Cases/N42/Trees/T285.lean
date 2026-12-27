import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 554dc9cf2ec951fb

namespace Marks.N42

def u285 : List (List Nat) := [[6, 25, 36],
    [6, 11, 30],
    [1, 10, 40],
    [0, 13, 29],
    [0, 23, 30],
    [6, 11, 24],
    [0, 7, 12],
    [6, 10, 20],
    [1, 37, 38],
    [7, 11, 20]]

theorem t285 : board.accepts grid128 (include_str "T285.txt") u285 = true := by native_decide

end Marks.N42
