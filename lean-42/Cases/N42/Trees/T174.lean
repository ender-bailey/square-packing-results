import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0262a69252be39d9

namespace Marks.N42

def u174 : List (List Nat) := [[9, 20, 30],
    [6, 23, 30],
    [8, 22, 30],
    [7, 20, 27],
    [0, 30, 42],
    [0, 8, 36],
    [1, 9, 28],
    [0, 14, 42],
    [1, 9, 16],
    [0, 15, 16],
    [0, 33, 40]]

theorem t174 : board.accepts grid128 (include_str "T174.txt") u174 = true := by native_decide

end Marks.N42
