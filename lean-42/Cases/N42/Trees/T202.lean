import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: cbfbf7efcbaff2d6

namespace Marks.N42

def u202 : List (List Nat) := [[13, 17, 27],
    [0, 8, 31],
    [1, 6, 31],
    [1, 14, 34],
    [1, 29, 32],
    [6, 35, 36],
    [1, 30, 37],
    [2, 32, 35],
    [1, 3, 27],
    [7, 17, 33],
    [15, 21, 23]]

theorem t202 : board.accepts grid128 (include_str "T202.txt") u202 = true := by native_decide

end Marks.N42
