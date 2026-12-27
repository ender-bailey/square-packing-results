import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: dbb07d1f7d6dcedc

namespace Marks.N42

def u253 : List (List Nat) := [[8, 18, 27],
    [1, 22, 26],
    [0, 25, 32],
    [0, 12, 34],
    [1, 4, 34],
    [1, 31, 36],
    [2, 11, 28],
    [1, 4, 13],
    [2, 8, 30],
    [2, 10, 11],
    [2, 9, 41]]

theorem t253 : board.accepts grid128 (include_str "T253.txt") u253 = true := by native_decide

end Marks.N42
