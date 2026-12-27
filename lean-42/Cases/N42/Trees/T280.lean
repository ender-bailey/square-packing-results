import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a59159b504376f9f

namespace Marks.N42

def u280 : List (List Nat) := [[6, 20, 33],
    [8, 13, 26],
    [6, 10, 34],
    [9, 13, 24],
    [6, 11, 18],
    [0, 23, 34],
    [1, 8, 22],
    [2, 24, 35],
    [1, 3, 7]]

theorem t280 : board.accepts grid128 (include_str "T280.txt") u280 = true := by native_decide

end Marks.N42
