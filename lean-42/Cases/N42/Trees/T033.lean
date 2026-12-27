import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c9ac4c1ed2011442

namespace Marks.N42

def u033 : List (List Nat) := [[6, 18, 30],
    [1, 25, 35],
    [13, 20, 23],
    [6, 9, 12],
    [0, 25, 37],
    [1, 16, 41],
    [2, 15, 19],
    [2, 8, 13],
    [7, 8, 19]]

theorem t033 : board.accepts grid128 (include_str "T033.txt") u033 = true := by native_decide

end Marks.N42
