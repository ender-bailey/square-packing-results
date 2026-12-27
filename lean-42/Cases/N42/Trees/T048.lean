import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 34ef092fe23a5865

namespace Marks.N42

def u048 : List (List Nat) := [[13, 25, 29],
    [1, 17, 43],
    [0, 31, 42],
    [6, 11, 28],
    [1, 27, 37],
    [1, 10, 13],
    [15, 23, 28],
    [8, 16, 17],
    [0, 22, 32],
    [2, 7, 9]]

theorem t048 : board.accepts grid128 (include_str "T048.txt") u048 = true := by native_decide

end Marks.N42
