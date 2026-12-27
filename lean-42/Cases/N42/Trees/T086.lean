import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 7ada8fc1873a0d05

namespace Marks.N42

def u086 : List (List Nat) := [[6, 15, 34],
    [7, 19, 30],
    [13, 16, 20],
    [2, 16, 18],
    [8, 15, 18],
    [2, 17, 29],
    [0, 10, 13],
    [2, 17, 23],
    [7, 14, 23],
    [0, 41, 42]]

theorem t086 : board.accepts grid128 (include_str "T086.txt") u086 = true := by native_decide

end Marks.N42
