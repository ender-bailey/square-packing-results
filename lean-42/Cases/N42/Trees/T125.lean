import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 4739f23913e61bdb

namespace Marks.N42

def u125 : List (List Nat) := [[6, 13, 38],
    [14, 19, 29],
    [14, 21, 27],
    [13, 15, 16],
    [0, 19, 37],
    [1, 27, 41],
    [7, 10, 25],
    [6, 7, 18],
    [0, 10, 16],
    [2, 35, 38]]

theorem t125 : board.accepts grid128 (include_str "T125.txt") u125 = true := by native_decide

end Marks.N42
