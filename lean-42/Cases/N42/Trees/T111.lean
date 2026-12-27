import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 41eff1e7d4796184

namespace Marks.N42

def u111 : List (List Nat) := [[8, 18, 34],
    [1, 22, 32],
    [0, 20, 26],
    [1, 9, 43],
    [8, 23, 25],
    [0, 29, 32],
    [1, 2, 19],
    [13, 19, 20],
    [0, 27, 33],
    [7, 9, 13]]

theorem t111 : board.accepts grid128 (include_str "T111.txt") u111 = true := by native_decide

end Marks.N42
