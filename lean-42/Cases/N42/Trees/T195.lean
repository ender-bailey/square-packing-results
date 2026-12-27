import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2c86ea18c31d3169

namespace Marks.N42

def u195 : List (List Nat) := [[1, 28, 32],
    [0, 25, 29],
    [1, 22, 38],
    [0, 19, 28],
    [0, 8, 44],
    [2, 6, 23],
    [0, 1, 44],
    [1, 4, 8],
    [1, 13, 42],
    [7, 13, 19],
    [0, 35, 40]]

theorem t195 : board.accepts grid128 (include_str "T195.txt") u195 = true := by native_decide

end Marks.N42
