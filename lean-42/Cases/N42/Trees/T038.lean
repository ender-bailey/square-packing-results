import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b128e342894035ab

namespace Marks.N42

def u038 : List (List Nat) := [[6, 25, 32],
    [0, 22, 38],
    [1, 24, 31],
    [0, 16, 29],
    [1, 15, 22],
    [7, 9, 25],
    [1, 6, 40],
    [1, 6, 24],
    [2, 7, 41],
    [2, 3, 35]]

theorem t038 : board.accepts grid128 (include_str "T038.txt") u038 = true := by native_decide

end Marks.N42
