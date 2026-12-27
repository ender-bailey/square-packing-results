import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: f5d05dc272026eef

namespace Marks.N42

def u274 : List (List Nat) := [[6, 20, 38],
    [8, 13, 34],
    [0, 6, 12],
    [1, 3, 19],
    [2, 10, 32],
    [0, 22, 33],
    [1, 10, 21],
    [2, 14, 23],
    [1, 2, 20]]

theorem t274 : board.accepts grid128 (include_str "T274.txt") u274 = true := by native_decide

end Marks.N42
