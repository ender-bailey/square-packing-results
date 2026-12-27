import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 33ddbb79ed2ce3cd

namespace Marks.N42

def u102 : List (List Nat) := [[1, 13, 31],
    [7, 26, 34],
    [7, 18, 19],
    [8, 21, 26],
    [6, 7, 26],
    [1, 23, 30],
    [6, 13, 37],
    [1, 14, 19],
    [7, 9, 24],
    [0, 9, 35]]

theorem t102 : board.accepts grid128 (include_str "T102.txt") u102 = true := by native_decide

end Marks.N42
