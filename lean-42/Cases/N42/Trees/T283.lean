import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 11c022f07385fe77

namespace Marks.N42

def u283 : List (List Nat) := [[6, 22, 38],
    [1, 8, 26],
    [14, 22, 24],
    [0, 10, 33],
    [14, 15, 17],
    [6, 10, 14],
    [1, 11, 26],
    [2, 22, 29],
    [1, 8, 23],
    [8, 9, 15]]

theorem t283 : board.accepts grid128 (include_str "T283.txt") u283 = true := by native_decide

end Marks.N42
