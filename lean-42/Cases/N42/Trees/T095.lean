import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: bb4a133e9b011126

namespace Marks.N42

def u095 : List (List Nat) := [[7, 25, 34],
    [13, 21, 22],
    [1, 17, 32],
    [1, 20, 29],
    [0, 12, 22],
    [0, 11, 26],
    [1, 13, 15],
    [2, 29, 38],
    [7, 8, 29],
    [0, 2, 3]]

theorem t095 : board.accepts grid128 (include_str "T095.txt") u095 = true := by native_decide

end Marks.N42
