import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0fbefcfc26dec66b

namespace Marks.N42

def u140 : List (List Nat) := [[6, 18, 27],
    [1, 13, 19],
    [6, 8, 12],
    [1, 21, 43],
    [7, 13, 37],
    [1, 7, 36],
    [1, 9, 12],
    [2, 10, 18],
    [2, 7, 37],
    [0, 8, 33],
    [7, 27, 35]]

theorem t140 : board.accepts grid128 (include_str "T140.txt") u140 = true := by native_decide

end Marks.N42
