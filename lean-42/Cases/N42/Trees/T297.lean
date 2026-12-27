import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b491cbecdd6615db

namespace Marks.N42

def u297 : List (List Nat) := [[6, 22, 37],
    [0, 22, 25],
    [0, 18, 20],
    [6, 10, 37],
    [7, 15, 30],
    [0, 22, 24],
    [0, 22, 27],
    [7, 17, 25],
    [14, 16, 21],
    [8, 9, 22],
    [9, 15, 16]]

theorem t297 : board.accepts grid128 (include_str "T297.txt") u297 = true := by native_decide

end Marks.N42
