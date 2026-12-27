import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a81c8c5afb083ff3

namespace Marks.N42

def u027 : List (List Nat) := [[7, 20, 36],
    [6, 17, 21],
    [2, 17, 27],
    [0, 4, 39],
    [8, 17, 20],
    [7, 10, 18],
    [8, 15, 19],
    [0, 4, 7],
    [0, 7, 41]]

theorem t027 : board.accepts grid128 (include_str "T027.txt") u027 = true := by native_decide

end Marks.N42
