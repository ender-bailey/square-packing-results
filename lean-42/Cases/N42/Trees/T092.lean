import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 84c395fdd2f13825

namespace Marks.N42

def u092 : List (List Nat) := [[6, 16, 38],
    [6, 7, 38],
    [13, 17, 23],
    [13, 19, 21],
    [0, 19, 26],
    [2, 16, 25],
    [2, 24, 27],
    [0, 13, 15],
    [9, 21, 28],
    [1, 8, 15]]

theorem t092 : board.accepts grid128 (include_str "T092.txt") u092 = true := by native_decide

end Marks.N42
