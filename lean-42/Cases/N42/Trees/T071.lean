import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a04ce9c31b21362f

namespace Marks.N42

def u071 : List (List Nat) := [[6, 14, 38],
    [8, 14, 31],
    [0, 12, 43],
    [0, 12, 17],
    [1, 22, 28],
    [15, 22, 29],
    [0, 29, 33],
    [0, 24, 36],
    [0, 8, 39],
    [2, 7, 21]]

theorem t071 : board.accepts grid128 (include_str "T071.txt") u071 = true := by native_decide

end Marks.N42
