import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 01cc2603875cca25

namespace Marks.N42

def u160 : List (List Nat) := [[6, 18, 32],
    [2, 32, 38],
    [7, 8, 26],
    [1, 15, 32],
    [1, 15, 25],
    [1, 26, 42],
    [2, 27, 28],
    [8, 16, 24],
    [1, 9, 23],
    [7, 10, 24],
    [0, 1, 6]]

theorem t160 : board.accepts grid128 (include_str "T160.txt") u160 = true := by native_decide

end Marks.N42
