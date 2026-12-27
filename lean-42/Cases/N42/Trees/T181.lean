import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 74f366d18e3b0500

namespace Marks.N42

def u181 : List (List Nat) := [[13, 27, 30],
    [6, 17, 24],
    [6, 8, 25],
    [6, 8, 34],
    [1, 16, 43],
    [1, 13, 24],
    [1, 6, 32],
    [1, 28, 41],
    [0, 9, 34],
    [0, 9, 37],
    [2, 16, 35]]

theorem t181 : board.accepts grid128 (include_str "T181.txt") u181 = true := by native_decide

end Marks.N42
