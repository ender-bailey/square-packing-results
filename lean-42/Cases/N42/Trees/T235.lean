import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 8c28460765a73694

namespace Marks.N42

def u235 : List (List Nat) := [[0, 32, 38],
    [6, 27, 28],
    [1, 31, 33],
    [1, 7, 25],
    [0, 26, 36],
    [8, 19, 21],
    [6, 9, 20],
    [0, 7, 26],
    [2, 8, 19],
    [2, 29, 36],
    [0, 1, 13]]

theorem t235 : board.accepts grid128 (include_str "T235.txt") u235 = true := by native_decide

end Marks.N42
