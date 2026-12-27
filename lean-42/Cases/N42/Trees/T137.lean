import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 9348cc5d86352df6

namespace Marks.N42

def u137 : List (List Nat) := [[6, 15, 25],
    [8, 17, 26],
    [6, 27, 37],
    [0, 14, 40],
    [2, 14, 34],
    [6, 11, 34],
    [0, 15, 39],
    [2, 6, 41],
    [7, 8, 13],
    [1, 7, 19],
    [7, 9, 21]]

theorem t137 : board.accepts grid128 (include_str "T137.txt") u137 = true := by native_decide

end Marks.N42
