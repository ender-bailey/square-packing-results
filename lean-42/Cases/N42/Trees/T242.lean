import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 22862b1659f64b13

namespace Marks.N42

def u242 : List (List Nat) := [[0, 27, 31],
    [6, 18, 33],
    [6, 16, 34],
    [0, 4, 28],
    [14, 20, 22],
    [1, 4, 27],
    [0, 13, 39],
    [0, 5, 9],
    [0, 8, 24],
    [1, 6, 21],
    [0, 9, 16]]

theorem t242 : board.accepts grid128 (include_str "T242.txt") u242 = true := by native_decide

end Marks.N42
