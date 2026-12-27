import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: f94de2cf4021116f

namespace Marks.N42

def u016 : List (List Nat) := [[8, 20, 35],
    [0, 10, 44],
    [1, 26, 41],
    [15, 20, 24],
    [8, 16, 22],
    [7, 20, 33],
    [2, 6, 42]]

theorem t016 : board.accepts grid128 (include_str "T016.txt") u016 = true := by native_decide

end Marks.N42
