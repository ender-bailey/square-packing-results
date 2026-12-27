import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: cb0fd6486dffbcae

namespace Marks.N42

def u252 : List (List Nat) := [[9, 26, 28],
    [0, 19, 22],
    [15, 25, 28],
    [0, 34, 38],
    [0, 7, 38],
    [1, 22, 41],
    [0, 6, 29],
    [0, 23, 29],
    [2, 31, 37],
    [2, 10, 17],
    [0, 33, 34]]

theorem t252 : board.accepts grid128 (include_str "T252.txt") u252 = true := by native_decide

end Marks.N42
