import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 54a8e05804ffd9ff

namespace Marks.N42

def u244 : List (List Nat) := [[6, 15, 30],
    [6, 15, 37],
    [13, 20, 26],
    [2, 17, 19],
    [0, 9, 36],
    [0, 3, 12],
    [1, 13, 41],
    [2, 11, 27],
    [2, 23, 33],
    [0, 7, 42],
    [0, 1, 33]]

theorem t244 : board.accepts grid128 (include_str "T244.txt") u244 = true := by native_decide

end Marks.N42
