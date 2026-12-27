import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 3d107d91565769df

namespace Marks.N42

def u096 : List (List Nat) := [[13, 20, 25],
    [7, 25, 29],
    [0, 16, 26],
    [0, 4, 17],
    [1, 31, 41],
    [0, 24, 35],
    [1, 21, 40],
    [1, 14, 23],
    [0, 3, 13],
    [2, 7, 23]]

theorem t096 : board.accepts grid128 (include_str "T096.txt") u096 = true := by native_decide

end Marks.N42
