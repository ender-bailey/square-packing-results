import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 931f830e428c7c0b

namespace Marks.N42

def u171 : List (List Nat) := [[1, 13, 36],
    [1, 25, 29],
    [6, 22, 24],
    [0, 20, 30],
    [2, 21, 31],
    [6, 8, 10],
    [1, 27, 42],
    [1, 35, 37],
    [2, 12, 24],
    [1, 6, 37],
    [0, 2, 6]]

theorem t171 : board.accepts grid128 (include_str "T171.txt") u171 = true := by native_decide

end Marks.N42
