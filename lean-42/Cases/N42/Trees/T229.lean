import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 41f03a4bc318f7f3

namespace Marks.N42

def u229 : List (List Nat) := [[7, 19, 25],
    [6, 17, 27],
    [8, 19, 20],
    [1, 22, 37],
    [7, 27, 28],
    [1, 10, 25],
    [0, 27, 42],
    [1, 6, 10],
    [7, 10, 21],
    [7, 16, 37],
    [2, 7, 15]]

theorem t229 : board.accepts grid128 (include_str "T229.txt") u229 = true := by native_decide

end Marks.N42
