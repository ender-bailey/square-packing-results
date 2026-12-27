import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a0e8f75f18812ed0

namespace Marks.N42

def u069 : List (List Nat) := [[2, 18, 26],
    [15, 20, 25],
    [0, 17, 36],
    [0, 15, 44],
    [1, 30, 42],
    [1, 4, 14],
    [0, 16, 40],
    [0, 11, 29],
    [2, 9, 38],
    [2, 6, 8]]

theorem t069 : board.accepts grid128 (include_str "T069.txt") u069 = true := by native_decide

end Marks.N42
