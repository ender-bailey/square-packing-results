import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2eefdd03976d9c23

namespace Marks.N42

def u065 : List (List Nat) := [[15, 19, 25],
    [0, 29, 31],
    [0, 31, 41],
    [0, 29, 42],
    [0, 15, 33],
    [0, 19, 42],
    [2, 11, 26],
    [0, 7, 28],
    [0, 1, 30],
    [1, 8, 14]]

theorem t065 : board.accepts grid128 (include_str "T065.txt") u065 = true := by native_decide

end Marks.N42
