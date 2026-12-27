import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 62a6b5ec24284355

namespace Marks.N42

def u142 : List (List Nat) := [[7, 21, 34],
    [1, 12, 28],
    [2, 22, 25],
    [1, 27, 29],
    [1, 12, 20],
    [0, 2, 12],
    [1, 17, 24],
    [1, 15, 20],
    [0, 1, 23],
    [7, 9, 35],
    [0, 7, 19]]

theorem t142 : board.accepts grid128 (include_str "T142.txt") u142 = true := by native_decide

end Marks.N42
