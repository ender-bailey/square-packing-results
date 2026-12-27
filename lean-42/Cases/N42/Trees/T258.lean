import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e372f51ae0b26c5b

namespace Marks.N42

def u258 : List (List Nat) := [[7, 10, 26],
    [6, 23, 27],
    [1, 22, 43],
    [6, 15, 22],
    [1, 12, 35],
    [1, 22, 33],
    [0, 15, 24],
    [6, 15, 20],
    [1, 8, 11],
    [7, 9, 37],
    [6, 7, 14]]

theorem t258 : board.accepts grid128 (include_str "T258.txt") u258 = true := by native_decide

end Marks.N42
