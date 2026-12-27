import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ed6d4d81236c4ecb

namespace Marks.N42

def u323 : List (List Nat) := [[1, 19, 25],
    [8, 26, 29],
    [2, 14, 26],
    [0, 12, 30],
    [2, 19, 41],
    [0, 38, 43],
    [6, 9, 33],
    [0, 21, 26],
    [7, 15, 24],
    [8, 14, 20],
    [0, 21, 40]]

theorem t323 : board.accepts grid128 (include_str "T323.txt") u323 = true := by native_decide

end Marks.N42
