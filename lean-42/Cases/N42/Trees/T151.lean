import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e812e499ff7b4be0

namespace Marks.N42

def u151 : List (List Nat) := [[7, 19, 37],
    [7, 13, 22],
    [6, 19, 21],
    [0, 32, 36],
    [13, 14, 29],
    [1, 27, 28],
    [2, 7, 36],
    [1, 14, 41],
    [2, 9, 19],
    [7, 11, 15],
    [0, 2, 20]]

theorem t151 : board.accepts grid128 (include_str "T151.txt") u151 = true := by native_decide

end Marks.N42
