import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 94657fc83ba4b7da

namespace Marks.N42

def u354 : List (List Nat) := [[0, 18, 27],
    [6, 10, 31],
    [2, 12, 32],
    [9, 19, 26],
    [1, 3, 26],
    [7, 17, 28],
    [14, 19, 23],
    [7, 16, 19],
    [1, 20, 24],
    [7, 11, 33],
    [1, 8, 33]]

theorem t354 : board.accepts grid128 (include_str "T354.txt") u354 = true := by native_decide

end Marks.N42
