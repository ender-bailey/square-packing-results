import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 72d1377bee9adcd7

namespace Marks.N42

def u300 : List (List Nat) := [[6, 23, 35],
    [1, 10, 26],
    [0, 18, 21],
    [8, 14, 26],
    [6, 11, 14],
    [1, 16, 29],
    [1, 20, 34],
    [1, 16, 33],
    [14, 21, 24],
    [14, 19, 21],
    [2, 21, 41]]

theorem t300 : board.accepts grid128 (include_str "T300.txt") u300 = true := by native_decide

end Marks.N42
