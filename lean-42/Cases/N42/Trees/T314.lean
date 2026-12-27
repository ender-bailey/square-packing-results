import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 09d1ff34edc92a6c

namespace Marks.N42

def u314 : List (List Nat) := [[6, 26, 31],
    [6, 20, 25],
    [14, 23, 27],
    [0, 12, 15],
    [2, 14, 30],
    [2, 20, 35],
    [0, 23, 27],
    [1, 9, 29],
    [2, 22, 33],
    [0, 6, 27],
    [8, 15, 16]]

theorem t314 : board.accepts grid128 (include_str "T314.txt") u314 = true := by native_decide

end Marks.N42
