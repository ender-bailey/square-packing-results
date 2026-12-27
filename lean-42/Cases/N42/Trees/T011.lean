import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 76eec5e7c2b9399c

namespace Marks.N42

def u011 : List (List Nat) := [[8, 20, 34],
    [9, 20, 28],
    [2, 7, 17],
    [7, 28, 36],
    [6, 8, 21],
    [7, 9, 15]]

theorem t011 : board.accepts grid128 (include_str "T011.txt") u011 = true := by native_decide

end Marks.N42
