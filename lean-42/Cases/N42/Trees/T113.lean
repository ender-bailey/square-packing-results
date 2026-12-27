import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: bf4abd57acc0a9fa

namespace Marks.N42

def u113 : List (List Nat) := [[0, 14, 38],
    [9, 20, 26],
    [13, 16, 19],
    [19, 21, 22],
    [7, 13, 17],
    [0, 27, 28],
    [0, 3, 19],
    [2, 19, 27],
    [0, 2, 22],
    [0, 21, 27]]

theorem t113 : board.accepts grid128 (include_str "T113.txt") u113 = true := by native_decide

end Marks.N42
