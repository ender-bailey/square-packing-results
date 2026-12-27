import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ff64005df62b3146

namespace Marks.N42

def u282 : List (List Nat) := [[6, 21, 38],
    [6, 22, 23],
    [9, 19, 24],
    [0, 5, 22],
    [0, 20, 34],
    [9, 15, 24],
    [1, 3, 20],
    [14, 20, 21],
    [8, 9, 28],
    [2, 3, 9]]

theorem t282 : board.accepts grid128 (include_str "T282.txt") u282 = true := by native_decide

end Marks.N42
