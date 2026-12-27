import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 4b8a28adbb49834f

namespace Marks.N42

def u291 : List (List Nat) := [[6, 25, 37],
    [6, 24, 28],
    [7, 16, 31],
    [0, 4, 38],
    [6, 9, 30],
    [6, 20, 21],
    [1, 17, 37],
    [2, 10, 36],
    [7, 17, 21],
    [0, 6, 11]]

theorem t291 : board.accepts grid128 (include_str "T291.txt") u291 = true := by native_decide

end Marks.N42
