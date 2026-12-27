import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 049d0dd7052086a5

namespace Marks.N42

def u173 : List (List Nat) := [[6, 31, 37],
    [13, 16, 28],
    [15, 19, 28],
    [0, 2, 25],
    [7, 13, 28],
    [1, 8, 38],
    [0, 7, 27],
    [0, 17, 23],
    [0, 29, 36],
    [2, 21, 37],
    [0, 7, 13]]

theorem t173 : board.accepts grid128 (include_str "T173.txt") u173 = true := by native_decide

end Marks.N42
