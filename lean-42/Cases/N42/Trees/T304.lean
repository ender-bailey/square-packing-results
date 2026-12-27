import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6864202322185693

namespace Marks.N42

def u304 : List (List Nat) := [[6, 26, 28],
    [6, 21, 30],
    [1, 18, 37],
    [1, 20, 31],
    [6, 23, 29],
    [1, 20, 36],
    [1, 8, 28],
    [1, 41, 42],
    [0, 6, 40],
    [1, 2, 27],
    [2, 3, 41]]

theorem t304 : board.accepts grid128 (include_str "T304.txt") u304 = true := by native_decide

end Marks.N42
