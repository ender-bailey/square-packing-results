import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 71b3a343977d098a

namespace Marks.N42

def u129 : List (List Nat) := [[9, 21, 27],
    [7, 21, 26],
    [0, 26, 29],
    [7, 21, 28],
    [2, 21, 38],
    [2, 14, 36],
    [1, 12, 36],
    [1, 15, 23],
    [0, 3, 34],
    [6, 14, 15]]

theorem t129 : board.accepts grid128 (include_str "T129.txt") u129 = true := by native_decide

end Marks.N42
