import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d4fab73bfe3bdaef

namespace Marks.N42

def u058 : List (List Nat) := [[13, 16, 31],
    [6, 16, 26],
    [6, 30, 37],
    [2, 27, 29],
    [0, 17, 40],
    [1, 7, 12],
    [7, 14, 17],
    [8, 15, 28],
    [2, 30, 37],
    [2, 7, 20]]

theorem t058 : board.accepts grid128 (include_str "T058.txt") u058 = true := by native_decide

end Marks.N42
