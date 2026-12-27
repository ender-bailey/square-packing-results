import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0d1d00e985d6c0e1

namespace Marks.N42

def u094 : List (List Nat) := [[7, 22, 37],
    [2, 13, 18],
    [1, 15, 18],
    [9, 27, 30],
    [15, 16, 19],
    [8, 18, 25],
    [1, 26, 33],
    [6, 9, 28],
    [1, 15, 33],
    [1, 6, 19]]

theorem t094 : board.accepts grid128 (include_str "T094.txt") u094 = true := by native_decide

end Marks.N42
