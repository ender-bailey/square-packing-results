import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d63e3e5859418739

namespace Marks.N42

def u074 : List (List Nat) := [[6, 25, 26],
    [6, 16, 18],
    [0, 19, 36],
    [1, 10, 28],
    [6, 14, 21],
    [0, 4, 33],
    [1, 14, 37],
    [0, 2, 30],
    [15, 21, 29],
    [7, 10, 23]]

theorem t074 : board.accepts grid128 (include_str "T074.txt") u074 = true := by native_decide

end Marks.N42
