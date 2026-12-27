import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: eca43c8d0d67df39

namespace Marks.N42

def u170 : List (List Nat) := [[9, 19, 25],
    [13, 20, 30],
    [2, 22, 31],
    [7, 29, 30],
    [0, 4, 43],
    [1, 18, 23],
    [8, 17, 21],
    [1, 22, 23],
    [0, 16, 21],
    [2, 28, 34],
    [0, 6, 35]]

theorem t170 : board.accepts grid128 (include_str "T170.txt") u170 = true := by native_decide

end Marks.N42
