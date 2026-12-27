import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 5e80d3dcb812f3e6

namespace Marks.N42

def u081 : List (List Nat) := [[13, 25, 28],
    [0, 14, 18],
    [0, 15, 25],
    [0, 36, 38],
    [1, 29, 42],
    [6, 28, 35],
    [2, 3, 26],
    [0, 2, 26],
    [2, 9, 24],
    [0, 7, 39]]

theorem t081 : board.accepts grid128 (include_str "T081.txt") u081 = true := by native_decide

end Marks.N42
