import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: f9995bc1063d4b8b

namespace Marks.N42

def u159 : List (List Nat) := [[8, 21, 31],
    [6, 17, 35],
    [13, 17, 19],
    [1, 3, 43],
    [2, 12, 36],
    [15, 22, 24],
    [2, 19, 24],
    [7, 15, 20],
    [7, 18, 20],
    [7, 8, 24],
    [0, 33, 35]]

theorem t159 : board.accepts grid128 (include_str "T159.txt") u159 = true := by native_decide

end Marks.N42
