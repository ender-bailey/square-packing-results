import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 58aef50899319b75

namespace Marks.N42

def u319 : List (List Nat) := [[8, 24, 31],
    [9, 14, 31],
    [2, 13, 34],
    [8, 13, 17],
    [6, 22, 28],
    [6, 11, 29],
    [0, 13, 37],
    [8, 14, 24],
    [9, 14, 17],
    [0, 10, 21],
    [2, 3, 21]]

theorem t319 : board.accepts grid128 (include_str "T319.txt") u319 = true := by native_decide

end Marks.N42
