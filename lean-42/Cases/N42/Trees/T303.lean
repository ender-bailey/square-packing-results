import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 4b3f6aed704e032f

namespace Marks.N42

def u303 : List (List Nat) := [[8, 26, 31],
    [1, 18, 22],
    [14, 16, 25],
    [1, 18, 30],
    [1, 16, 18],
    [0, 12, 21],
    [0, 20, 37],
    [1, 3, 16],
    [2, 10, 37],
    [1, 2, 23],
    [8, 9, 23]]

theorem t303 : board.accepts grid128 (include_str "T303.txt") u303 = true := by native_decide

end Marks.N42
