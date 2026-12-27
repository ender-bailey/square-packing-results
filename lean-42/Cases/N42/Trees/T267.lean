import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 24da1b771a869285

namespace Marks.N42

def u267 : List (List Nat) := [[6, 23, 32],
    [1, 8, 17],
    [7, 15, 18],
    [2, 23, 24],
    [2, 24, 34],
    [2, 6, 13]]

theorem t267 : board.accepts grid128 (include_str "T267.txt") u267 = true := by native_decide

end Marks.N42
