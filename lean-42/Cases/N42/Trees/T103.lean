import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 3bbcf4c5abc8ad5e

namespace Marks.N42

def u103 : List (List Nat) := [[6, 17, 30],
    [8, 23, 26],
    [8, 17, 29],
    [7, 24, 30],
    [15, 19, 23],
    [8, 23, 24],
    [2, 16, 34],
    [7, 14, 36],
    [0, 28, 34],
    [0, 28, 33]]

theorem t103 : board.accepts grid128 (include_str "T103.txt") u103 = true := by native_decide

end Marks.N42
