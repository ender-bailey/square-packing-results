import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6c10ec8f33a9b3bf

namespace Marks.N42

def u308 : List (List Nat) := [[2, 25, 32],
    [0, 18, 28],
    [2, 23, 26],
    [9, 13, 30],
    [2, 13, 16],
    [7, 15, 34],
    [1, 16, 27],
    [2, 6, 24],
    [2, 6, 22],
    [6, 13, 23],
    [8, 9, 14]]

theorem t308 : board.accepts grid128 (include_str "T308.txt") u308 = true := by native_decide

end Marks.N42
