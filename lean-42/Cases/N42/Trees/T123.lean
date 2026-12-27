import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e5d54dea6dba6245

namespace Marks.N42

def u123 : List (List Nat) := [[13, 15, 27],
    [7, 13, 33],
    [13, 15, 26],
    [6, 19, 23],
    [13, 14, 19],
    [1, 24, 29],
    [8, 18, 20],
    [0, 4, 13],
    [6, 8, 15],
    [2, 8, 41]]

theorem t123 : board.accepts grid128 (include_str "T123.txt") u123 = true := by native_decide

end Marks.N42
