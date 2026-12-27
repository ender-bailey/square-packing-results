import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ae6e86248e8b0ac7

namespace Marks.N42

def u338 : List (List Nat) := [[1, 19, 34],
    [1, 18, 43],
    [7, 14, 31],
    [0, 14, 28],
    [9, 13, 26],
    [1, 10, 38],
    [14, 21, 22],
    [1, 11, 14],
    [1, 20, 21],
    [0, 12, 24],
    [8, 10, 15]]

theorem t338 : board.accepts grid128 (include_str "T338.txt") u338 = true := by native_decide

end Marks.N42
