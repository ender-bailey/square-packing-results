import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e69ad8272d51b8bb

namespace Marks.N42

def u316 : List (List Nat) := [[1, 19, 38],
    [1, 19, 26],
    [14, 16, 28],
    [0, 12, 33],
    [8, 9, 31],
    [1, 11, 25],
    [8, 28, 35],
    [7, 15, 28],
    [0, 6, 34],
    [1, 2, 4],
    [19, 21, 24]]

theorem t316 : board.accepts grid128 (include_str "T316.txt") u316 = true := by native_decide

end Marks.N42
