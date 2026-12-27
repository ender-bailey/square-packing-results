import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 93c6fa398aef7521

namespace Marks.N42

def u223 : List (List Nat) := [[7, 27, 31],
    [6, 18, 22],
    [6, 8, 35],
    [2, 17, 30],
    [0, 17, 25],
    [0, 26, 27],
    [6, 11, 37],
    [0, 32, 35],
    [2, 8, 11],
    [2, 16, 37],
    [6, 7, 9]]

theorem t223 : board.accepts grid128 (include_str "T223.txt") u223 = true := by native_decide

end Marks.N42
