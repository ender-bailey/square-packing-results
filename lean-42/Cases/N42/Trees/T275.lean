import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ef246dc113a1296c

namespace Marks.N42

def u275 : List (List Nat) := [[6, 21, 33],
    [8, 27, 28],
    [0, 5, 13],
    [1, 3, 29],
    [8, 10, 22],
    [7, 29, 36],
    [1, 15, 41],
    [7, 17, 24],
    [7, 16, 23]]

theorem t275 : board.accepts grid128 (include_str "T275.txt") u275 = true := by native_decide

end Marks.N42
