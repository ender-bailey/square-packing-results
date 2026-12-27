import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 71c4fb41a2881722

namespace Marks.N42

def u204 : List (List Nat) := [[6, 18, 34],
    [1, 25, 33],
    [9, 26, 27],
    [1, 16, 38],
    [13, 20, 27],
    [1, 29, 34],
    [1, 6, 34],
    [9, 21, 22],
    [1, 7, 35],
    [0, 19, 21],
    [0, 6, 13]]

theorem t204 : board.accepts grid128 (include_str "T204.txt") u204 = true := by native_decide

end Marks.N42
