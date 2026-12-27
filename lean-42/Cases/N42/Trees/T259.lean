import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 562e2d405f85ac4b

namespace Marks.N42

def u259 : List (List Nat) := [[13, 17, 24],
    [8, 18, 29],
    [1, 18, 35],
    [1, 10, 31],
    [1, 9, 26],
    [8, 14, 36],
    [6, 15, 21],
    [2, 15, 22],
    [0, 11, 39],
    [0, 26, 33],
    [0, 2, 33]]

theorem t259 : board.accepts grid128 (include_str "T259.txt") u259 = true := by native_decide

end Marks.N42
