import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a324668acb41eaed

namespace Marks.N42

def u313 : List (List Nat) := [[6, 25, 28],
    [2, 20, 26],
    [6, 12, 19],
    [2, 6, 12],
    [6, 10, 23],
    [0, 22, 42],
    [7, 34, 36],
    [1, 2, 36],
    [7, 11, 28],
    [2, 11, 41],
    [8, 9, 16]]

theorem t313 : board.accepts grid128 (include_str "T313.txt") u313 = true := by native_decide

end Marks.N42
