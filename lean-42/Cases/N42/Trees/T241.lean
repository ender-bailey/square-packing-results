import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b94edb25b6239f7e

namespace Marks.N42

def u241 : List (List Nat) := [[6, 18, 21],
    [13, 22, 27],
    [1, 20, 35],
    [7, 17, 34],
    [2, 27, 36],
    [1, 17, 20],
    [0, 12, 25],
    [2, 12, 33],
    [0, 32, 40],
    [7, 14, 20],
    [0, 21, 33]]

theorem t241 : board.accepts grid128 (include_str "T241.txt") u241 = true := by native_decide

end Marks.N42
