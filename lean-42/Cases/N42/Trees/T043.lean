import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 97dc2a303034869c

namespace Marks.N42

def u043 : List (List Nat) := [[6, 16, 31],
    [0, 19, 29],
    [8, 17, 28],
    [13, 21, 23],
    [0, 16, 19],
    [15, 19, 21],
    [1, 35, 42],
    [0, 1, 34],
    [7, 21, 24],
    [0, 14, 15]]

theorem t043 : board.accepts grid128 (include_str "T043.txt") u043 = true := by native_decide

end Marks.N42
