import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 9f5b330f576a4334

namespace Marks.N42

def u215 : List (List Nat) := [[13, 19, 31],
    [1, 18, 29],
    [6, 24, 29],
    [7, 21, 31],
    [0, 19, 43],
    [1, 9, 34],
    [2, 17, 18],
    [0, 27, 35],
    [2, 7, 32],
    [7, 10, 15],
    [9, 15, 35]]

theorem t215 : board.accepts grid128 (include_str "T215.txt") u215 = true := by native_decide

end Marks.N42
