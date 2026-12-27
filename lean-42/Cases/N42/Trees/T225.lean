import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b7edaa3712bf5807

namespace Marks.N42

def u225 : List (List Nat) := [[1, 19, 30],
    [13, 28, 29],
    [8, 19, 22],
    [1, 17, 27],
    [1, 38, 42],
    [1, 21, 29],
    [8, 15, 35],
    [13, 20, 24],
    [0, 3, 15],
    [7, 16, 21],
    [2, 27, 35]]

theorem t225 : board.accepts grid128 (include_str "T225.txt") u225 = true := by native_decide

end Marks.N42
