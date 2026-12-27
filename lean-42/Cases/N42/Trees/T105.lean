import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ff7ef3b2798c617e

namespace Marks.N42

def u105 : List (List Nat) := [[6, 27, 31],
    [0, 15, 31],
    [6, 16, 23],
    [0, 4, 29],
    [0, 15, 34],
    [8, 15, 27],
    [7, 14, 33],
    [1, 15, 35],
    [2, 10, 21],
    [7, 15, 23]]

theorem t105 : board.accepts grid128 (include_str "T105.txt") u105 = true := by native_decide

end Marks.N42
