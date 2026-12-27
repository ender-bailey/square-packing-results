import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 239838cddf3ec404

namespace Marks.N42

def u136 : List (List Nat) := [[13, 17, 29],
    [9, 13, 25],
    [8, 20, 25],
    [0, 25, 33],
    [7, 10, 29],
    [0, 4, 24],
    [0, 11, 42],
    [2, 6, 37],
    [0, 16, 22],
    [0, 7, 34],
    [0, 1, 7]]

theorem t136 : board.accepts grid128 (include_str "T136.txt") u136 = true := by native_decide

end Marks.N42
