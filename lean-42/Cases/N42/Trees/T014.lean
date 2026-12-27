import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 12feedc7d983f629

namespace Marks.N42

def u014 : List (List Nat) := [[6, 21, 34],
    [0, 2, 44],
    [1, 6, 30],
    [9, 13, 16],
    [8, 15, 29],
    [2, 29, 37],
    [2, 33, 35]]

theorem t014 : board.accepts grid128 (include_str "T014.txt") u014 = true := by native_decide

end Marks.N42
