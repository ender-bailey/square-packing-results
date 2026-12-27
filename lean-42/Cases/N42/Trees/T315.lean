import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 4ac291cdf947eead

namespace Marks.N42

def u315 : List (List Nat) := [[8, 25, 29],
    [2, 13, 26],
    [6, 10, 29],
    [9, 14, 27],
    [8, 9, 26],
    [6, 11, 17],
    [2, 25, 29],
    [9, 15, 28],
    [1, 2, 29],
    [0, 40, 42],
    [1, 2, 40]]

theorem t315 : board.accepts grid128 (include_str "T315.txt") u315 = true := by native_decide

end Marks.N42
