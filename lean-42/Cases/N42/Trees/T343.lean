import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 7fea6c0fc9bdfa9d

namespace Marks.N42

def u343 : List (List Nat) := [[6, 26, 29],
    [1, 18, 28],
    [0, 14, 26],
    [2, 26, 29],
    [2, 20, 34],
    [2, 13, 29],
    [9, 20, 21],
    [1, 20, 41],
    [2, 11, 14],
    [1, 2, 38],
    [2, 3, 27]]

theorem t343 : board.accepts grid128 (include_str "T343.txt") u343 = true := by native_decide

end Marks.N42
