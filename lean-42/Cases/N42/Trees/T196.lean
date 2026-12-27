import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 8cb16fd4ed17fd0c

namespace Marks.N42

def u196 : List (List Nat) := [[6, 11, 31],
    [6, 27, 30],
    [6, 16, 24],
    [0, 10, 18],
    [0, 8, 38],
    [6, 10, 15],
    [8, 19, 23],
    [2, 29, 34],
    [0, 9, 24],
    [0, 1, 15],
    [2, 21, 29]]

theorem t196 : board.accepts grid128 (include_str "T196.txt") u196 = true := by native_decide

end Marks.N42
