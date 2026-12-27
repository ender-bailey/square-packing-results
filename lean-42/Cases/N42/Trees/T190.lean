import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: bb7844fb3ff960d3

namespace Marks.N42

def u190 : List (List Nat) := [[0, 17, 30],
    [0, 20, 38],
    [0, 15, 18],
    [1, 25, 41],
    [1, 15, 36],
    [0, 26, 35],
    [1, 23, 33],
    [7, 18, 25],
    [0, 10, 15],
    [1, 7, 37],
    [2, 6, 14]]

theorem t190 : board.accepts grid128 (include_str "T190.txt") u190 = true := by native_decide

end Marks.N42
