import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a5ad0e360b0fab8a

namespace Marks.N42

def u024 : List (List Nat) := [[8, 19, 36],
    [14, 20, 29],
    [9, 13, 19],
    [1, 14, 22],
    [2, 28, 30],
    [0, 24, 41],
    [0, 8, 41],
    [2, 23, 30],
    [0, 33, 41]]

theorem t024 : board.accepts grid128 (include_str "T024.txt") u024 = true := by native_decide

end Marks.N42
