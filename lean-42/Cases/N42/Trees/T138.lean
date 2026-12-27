import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 60e68d1b42f7625e

namespace Marks.N42

def u138 : List (List Nat) := [[6, 12, 32],
    [7, 25, 30],
    [1, 12, 40],
    [0, 3, 25],
    [0, 15, 27],
    [0, 17, 22],
    [0, 3, 17],
    [0, 13, 24],
    [2, 11, 25],
    [7, 18, 35],
    [0, 26, 32]]

theorem t138 : board.accepts grid128 (include_str "T138.txt") u138 = true := by native_decide

end Marks.N42
