import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 974881cac078549f

namespace Marks.N42

def u044 : List (List Nat) := [[6, 17, 31],
    [6, 9, 36],
    [1, 12, 42],
    [8, 16, 26],
    [1, 28, 42],
    [0, 30, 35],
    [1, 7, 29],
    [7, 9, 17],
    [7, 10, 33],
    [15, 21, 22]]

theorem t044 : board.accepts grid128 (include_str "T044.txt") u044 = true := by native_decide

end Marks.N42
