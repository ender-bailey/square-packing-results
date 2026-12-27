import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2a0ea8592d5a21dd

namespace Marks.N42

def u228 : List (List Nat) := [[13, 21, 31],
    [0, 20, 25],
    [6, 8, 18],
    [1, 6, 25],
    [8, 16, 34],
    [1, 23, 25],
    [1, 4, 15],
    [0, 24, 33],
    [2, 10, 12],
    [1, 13, 21],
    [0, 28, 35]]

theorem t228 : board.accepts grid128 (include_str "T228.txt") u228 = true := by native_decide

end Marks.N42
