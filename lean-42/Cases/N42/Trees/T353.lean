import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 83fac947b2a02b5b

namespace Marks.N42

def u353 : List (List Nat) := [[0, 14, 31],
    [6, 12, 33],
    [6, 10, 32],
    [6, 20, 28],
    [2, 13, 22],
    [1, 11, 34],
    [9, 15, 30],
    [2, 6, 16],
    [2, 12, 23],
    [2, 12, 38],
    [1, 2, 12]]

theorem t353 : board.accepts grid128 (include_str "T353.txt") u353 = true := by native_decide

end Marks.N42
