import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 3a1c15e74812c30d

namespace Marks.N42

def u036 : List (List Nat) := [[8, 19, 34],
    [13, 19, 30],
    [1, 6, 38],
    [6, 10, 24],
    [2, 18, 41],
    [2, 11, 34],
    [1, 7, 42],
    [1, 3, 41],
    [0, 32, 34]]

theorem t036 : board.accepts grid128 (include_str "T036.txt") u036 = true := by native_decide

end Marks.N42
