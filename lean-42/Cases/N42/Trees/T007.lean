import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2b88390257d4fc76

namespace Marks.N42

def u007 : List (List Nat) := [[8, 22, 35],
    [1, 15, 37],
    [0, 16, 23],
    [0, 24, 29],
    [0, 20, 39]]

theorem t007 : board.accepts grid128 (include_str "T007.txt") u007 = true := by native_decide

end Marks.N42
