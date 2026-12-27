import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a8e554847af7fb64

namespace Marks.N42

def u182 : List (List Nat) := [[14, 20, 25],
    [7, 22, 25],
    [6, 16, 29],
    [9, 13, 28],
    [7, 18, 34],
    [1, 22, 29],
    [0, 26, 41],
    [7, 9, 18],
    [7, 9, 28],
    [7, 10, 35],
    [0, 13, 21]]

theorem t182 : board.accepts grid128 (include_str "T182.txt") u182 = true := by native_decide

end Marks.N42
