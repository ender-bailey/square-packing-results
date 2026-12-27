import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e5d7f594ea2c2d7e

namespace Marks.N42

def u026 : List (List Nat) := [[7, 19, 34],
    [0, 28, 30],
    [9, 27, 29],
    [7, 20, 31],
    [0, 35, 43],
    [0, 19, 40],
    [2, 16, 22],
    [1, 9, 21],
    [0, 3, 4]]

theorem t026 : board.accepts grid128 (include_str "T026.txt") u026 = true := by native_decide

end Marks.N42
