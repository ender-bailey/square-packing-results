import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0ed001149b205f21

namespace Marks.N42

def u320 : List (List Nat) := [[6, 12, 28],
    [8, 24, 30],
    [6, 11, 27],
    [7, 17, 22],
    [0, 5, 20],
    [2, 25, 35],
    [2, 10, 42],
    [2, 24, 29],
    [7, 11, 27],
    [7, 11, 35],
    [9, 13, 21]]

theorem t320 : board.accepts grid128 (include_str "T320.txt") u320 = true := by native_decide

end Marks.N42
