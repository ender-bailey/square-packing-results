import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 4466257a93d9e42c

namespace Marks.N42

def u257 : List (List Nat) := [[14, 22, 25],
    [0, 19, 38],
    [8, 24, 29],
    [6, 18, 20],
    [0, 11, 38],
    [6, 9, 22],
    [2, 22, 42],
    [2, 15, 24],
    [1, 15, 16],
    [7, 8, 10],
    [2, 8, 9]]

theorem t257 : board.accepts grid128 (include_str "T257.txt") u257 = true := by native_decide

end Marks.N42
