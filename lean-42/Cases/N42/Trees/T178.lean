import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6e09852966b92546

namespace Marks.N42

def u178 : List (List Nat) := [[1, 25, 32],
    [6, 10, 18],
    [8, 16, 35],
    [1, 4, 26],
    [0, 32, 43],
    [6, 10, 21],
    [0, 4, 37],
    [2, 10, 14],
    [6, 7, 23],
    [2, 8, 10],
    [0, 7, 35]]

theorem t178 : board.accepts grid128 (include_str "T178.txt") u178 = true := by native_decide

end Marks.N42
