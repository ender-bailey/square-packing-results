import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 50013eabfc516d51

namespace Marks.N42

def u153 : List (List Nat) := [[14, 25, 28],
    [7, 17, 30],
    [1, 17, 29],
    [8, 24, 28],
    [7, 27, 30],
    [2, 20, 37],
    [0, 3, 39],
    [2, 25, 31],
    [1, 7, 16],
    [2, 21, 30],
    [2, 9, 15]]

theorem t153 : board.accepts grid128 (include_str "T153.txt") u153 = true := by native_decide

end Marks.N42
