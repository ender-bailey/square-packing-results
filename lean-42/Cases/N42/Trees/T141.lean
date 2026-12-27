import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 1f62b2187e38bc51

namespace Marks.N42

def u141 : List (List Nat) := [[6, 23, 33],
    [9, 13, 31],
    [13, 24, 27],
    [15, 24, 25],
    [0, 12, 37],
    [1, 3, 38],
    [0, 20, 41],
    [7, 20, 23],
    [0, 3, 27],
    [0, 2, 37],
    [6, 8, 20]]

theorem t141 : board.accepts grid128 (include_str "T141.txt") u141 = true := by native_decide

end Marks.N42
