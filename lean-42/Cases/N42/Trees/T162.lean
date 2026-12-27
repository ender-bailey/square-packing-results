import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 479421d56e549777

namespace Marks.N42

def u162 : List (List Nat) := [[6, 8, 31],
    [6, 10, 30],
    [6, 17, 34],
    [13, 14, 16],
    [13, 19, 24],
    [2, 16, 36],
    [7, 14, 29],
    [9, 28, 29],
    [0, 37, 41],
    [6, 9, 37],
    [7, 9, 11]]

theorem t162 : board.accepts grid128 (include_str "T162.txt") u162 = true := by native_decide

end Marks.N42
