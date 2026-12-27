import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 03ce6bcdbac5a62b

namespace Marks.N42

def u028 : List (List Nat) := [[6, 24, 35],
    [13, 23, 26],
    [0, 6, 26],
    [2, 12, 21],
    [2, 15, 25],
    [0, 24, 43],
    [15, 22, 23],
    [7, 11, 13],
    [1, 7, 33]]

theorem t028 : board.accepts grid128 (include_str "T028.txt") u028 = true := by native_decide

end Marks.N42
