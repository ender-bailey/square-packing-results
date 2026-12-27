import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 97897a12e3cdabb3

namespace Marks.N42

def u047 : List (List Nat) := [[9, 21, 35],
    [6, 9, 26],
    [2, 27, 38],
    [6, 26, 37],
    [8, 16, 28],
    [7, 10, 36],
    [1, 9, 19],
    [0, 2, 16],
    [0, 11, 21],
    [0, 2, 8]]

theorem t047 : board.accepts grid128 (include_str "T047.txt") u047 = true := by native_decide

end Marks.N42
