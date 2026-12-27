import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6e295ba73eee3a7f

namespace Marks.N42

def u337 : List (List Nat) := [[8, 25, 31],
    [6, 22, 29],
    [6, 23, 26],
    [0, 10, 30],
    [0, 5, 19],
    [2, 26, 34],
    [2, 10, 25],
    [2, 11, 22],
    [0, 22, 39],
    [0, 14, 23],
    [1, 2, 6]]

theorem t337 : board.accepts grid128 (include_str "T337.txt") u337 = true := by native_decide

end Marks.N42
