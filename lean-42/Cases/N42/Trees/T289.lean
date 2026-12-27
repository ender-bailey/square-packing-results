import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a964667bac2a7369

namespace Marks.N42

def u289 : List (List Nat) := [[6, 22, 34],
    [8, 28, 30],
    [6, 20, 23],
    [0, 14, 32],
    [1, 33, 38],
    [2, 3, 19],
    [2, 21, 36],
    [1, 2, 26],
    [7, 17, 18],
    [0, 21, 37]]

theorem t289 : board.accepts grid128 (include_str "T289.txt") u289 = true := by native_decide

end Marks.N42
