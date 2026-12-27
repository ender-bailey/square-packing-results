import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a2a60311a8c6e89a

namespace Marks.N42

def u245 : List (List Nat) := [[8, 20, 27],
    [6, 15, 27],
    [13, 15, 29],
    [6, 27, 34],
    [13, 19, 27],
    [1, 22, 42],
    [0, 15, 29],
    [9, 15, 29],
    [1, 6, 15],
    [1, 6, 42],
    [0, 7, 16]]

theorem t245 : board.accepts grid128 (include_str "T245.txt") u245 = true := by native_decide

end Marks.N42
