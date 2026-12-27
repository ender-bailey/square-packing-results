import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 1d7469fa8878e009

namespace Marks.N42

def u276 : List (List Nat) := [[6, 20, 32],
    [1, 10, 43],
    [8, 13, 28],
    [2, 25, 38],
    [1, 8, 32],
    [0, 41, 43],
    [1, 18, 25],
    [0, 6, 22],
    [0, 6, 37]]

theorem t276 : board.accepts grid128 (include_str "T276.txt") u276 = true := by native_decide

end Marks.N42
