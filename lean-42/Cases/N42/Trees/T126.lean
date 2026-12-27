import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b3315775d51fc792

namespace Marks.N42

def u126 : List (List Nat) := [[6, 15, 32],
    [6, 17, 36],
    [1, 28, 30],
    [7, 22, 27],
    [7, 10, 37],
    [6, 8, 33],
    [0, 8, 26],
    [0, 16, 42],
    [2, 33, 34],
    [8, 15, 23]]

theorem t126 : board.accepts grid128 (include_str "T126.txt") u126 = true := by native_decide

end Marks.N42
