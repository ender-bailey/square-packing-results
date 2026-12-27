import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 8ef5b23fa368bd6d

namespace Marks.N42

def u040 : List (List Nat) := [[7, 19, 35],
    [13, 14, 17],
    [2, 18, 36],
    [7, 18, 28],
    [2, 8, 32],
    [1, 15, 29],
    [0, 2, 23],
    [0, 3, 40],
    [0, 3, 14],
    [2, 32, 33]]

theorem t040 : board.accepts grid128 (include_str "T040.txt") u040 = true := by native_decide

end Marks.N42
