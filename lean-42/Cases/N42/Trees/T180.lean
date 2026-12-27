import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a1efe05ba892121e

namespace Marks.N42

def u180 : List (List Nat) := [[13, 16, 27],
    [6, 12, 35],
    [7, 25, 28],
    [7, 27, 36],
    [0, 13, 33],
    [1, 12, 15],
    [6, 14, 22],
    [0, 9, 40],
    [1, 28, 35],
    [0, 9, 39],
    [0, 1, 8]]

theorem t180 : board.accepts grid128 (include_str "T180.txt") u180 = true := by native_decide

end Marks.N42
