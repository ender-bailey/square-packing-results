import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ee34da1771784e33

namespace Marks.N42

def u023 : List (List Nat) := [[8, 19, 35],
    [1, 4, 21],
    [0, 8, 25],
    [0, 36, 43],
    [2, 22, 34],
    [0, 8, 13],
    [7, 10, 14],
    [7, 15, 33]]

theorem t023 : board.accepts grid128 (include_str "T023.txt") u023 = true := by native_decide

end Marks.N42
