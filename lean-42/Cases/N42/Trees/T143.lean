import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 531b9d21266d9ab2

namespace Marks.N42

def u143 : List (List Nat) := [[8, 18, 26],
    [8, 21, 30],
    [2, 18, 31],
    [1, 22, 36],
    [1, 21, 30],
    [0, 28, 29],
    [2, 18, 35],
    [8, 13, 21],
    [1, 33, 41],
    [2, 9, 33],
    [6, 9, 13]]

theorem t143 : board.accepts grid128 (include_str "T143.txt") u143 = true := by native_decide

end Marks.N42
