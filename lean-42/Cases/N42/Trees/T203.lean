import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 747a7e7cc1ad429a

namespace Marks.N42

def u203 : List (List Nat) := [[6, 14, 26],
    [1, 13, 33],
    [15, 19, 29],
    [2, 26, 27],
    [8, 22, 23],
    [1, 25, 31],
    [0, 34, 36],
    [8, 23, 29],
    [0, 3, 22],
    [2, 7, 10],
    [0, 8, 20]]

theorem t203 : board.accepts grid128 (include_str "T203.txt") u203 = true := by native_decide

end Marks.N42
