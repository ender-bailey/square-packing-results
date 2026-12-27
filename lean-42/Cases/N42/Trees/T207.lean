import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d1b625cef2782346

namespace Marks.N42

def u207 : List (List Nat) := [[1, 32, 38],
    [7, 10, 34],
    [6, 16, 19],
    [6, 15, 23],
    [7, 18, 36],
    [1, 4, 33],
    [7, 10, 27],
    [0, 6, 44],
    [8, 14, 28],
    [1, 3, 6],
    [0, 8, 14]]

theorem t207 : board.accepts grid128 (include_str "T207.txt") u207 = true := by native_decide

end Marks.N42
