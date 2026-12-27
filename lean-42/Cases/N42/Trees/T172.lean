import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 738138a6c6e8bccc

namespace Marks.N42

def u172 : List (List Nat) := [[13, 15, 28],
    [6, 16, 36],
    [1, 14, 43],
    [8, 10, 34],
    [1, 24, 30],
    [0, 21, 30],
    [2, 23, 25],
    [1, 24, 41],
    [19, 20, 23],
    [0, 3, 20],
    [0, 9, 14]]

theorem t172 : board.accepts grid128 (include_str "T172.txt") u172 = true := by native_decide

end Marks.N42
