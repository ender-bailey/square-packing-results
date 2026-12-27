import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 3a2f9a04405d7305

namespace Marks.N42

def u288 : List (List Nat) := [[6, 25, 34],
    [1, 19, 28],
    [1, 18, 34],
    [7, 16, 36],
    [0, 14, 29],
    [2, 23, 38],
    [1, 10, 12],
    [2, 3, 28],
    [14, 20, 23],
    [2, 14, 15]]

theorem t288 : board.accepts grid128 (include_str "T288.txt") u288 = true := by native_decide

end Marks.N42
