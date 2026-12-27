import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: efabd636ae3d05bd

namespace Marks.N42

def u154 : List (List Nat) := [[6, 27, 29],
    [8, 18, 19],
    [13, 16, 24],
    [1, 9, 40],
    [0, 4, 22],
    [0, 20, 22],
    [0, 3, 23],
    [6, 8, 13],
    [0, 16, 20],
    [6, 14, 20],
    [0, 7, 33]]

theorem t154 : board.accepts grid128 (include_str "T154.txt") u154 = true := by native_decide

end Marks.N42
