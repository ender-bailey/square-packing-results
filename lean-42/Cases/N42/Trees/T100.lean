import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0c42e798e4d7b08f

namespace Marks.N42

def u100 : List (List Nat) := [[6, 21, 37],
    [6, 15, 29],
    [0, 9, 31],
    [1, 12, 16],
    [9, 27, 28],
    [0, 30, 34],
    [9, 20, 23],
    [2, 24, 30],
    [7, 13, 15],
    [2, 34, 35]]

theorem t100 : board.accepts grid128 (include_str "T100.txt") u100 = true := by native_decide

end Marks.N42
