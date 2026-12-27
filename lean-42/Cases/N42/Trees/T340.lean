import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 23948d3c63d92992

namespace Marks.N42

def u340 : List (List Nat) := [[6, 9, 32],
    [0, 18, 40],
    [0, 18, 32],
    [0, 10, 27],
    [14, 24, 27],
    [6, 11, 15],
    [0, 10, 36],
    [2, 26, 32],
    [2, 11, 20],
    [7, 31, 35],
    [1, 8, 19]]

theorem t340 : board.accepts grid128 (include_str "T340.txt") u340 = true := by native_decide

end Marks.N42
