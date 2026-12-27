import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: cb99544484cc058f

namespace Marks.N42

def u185 : List (List Nat) := [[13, 18, 21],
    [8, 19, 30],
    [0, 30, 31],
    [2, 29, 32],
    [2, 15, 38],
    [9, 14, 26],
    [2, 15, 34],
    [1, 3, 33],
    [0, 29, 34],
    [1, 2, 13],
    [1, 6, 14]]

theorem t185 : board.accepts grid128 (include_str "T185.txt") u185 = true := by native_decide

end Marks.N42
