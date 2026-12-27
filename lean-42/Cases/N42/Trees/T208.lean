import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d1b23a5ff65d9712

namespace Marks.N42

def u208 : List (List Nat) := [[6, 16, 25],
    [14, 16, 30],
    [6, 14, 17],
    [6, 7, 25],
    [2, 6, 34],
    [1, 12, 30],
    [1, 31, 37],
    [1, 3, 34],
    [2, 14, 42],
    [0, 1, 4],
    [6, 7, 21]]

theorem t208 : board.accepts grid128 (include_str "T208.txt") u208 = true := by native_decide

end Marks.N42
