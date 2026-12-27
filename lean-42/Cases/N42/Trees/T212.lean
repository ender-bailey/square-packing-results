import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 3bbeb328c4bf7fbd

namespace Marks.N42

def u212 : List (List Nat) := [[13, 23, 30],
    [1, 14, 38],
    [6, 7, 32],
    [0, 17, 26],
    [0, 29, 30],
    [8, 15, 36],
    [0, 14, 27],
    [0, 11, 19],
    [7, 20, 21],
    [15, 16, 22],
    [8, 20, 21]]

theorem t212 : board.accepts grid128 (include_str "T212.txt") u212 = true := by native_decide

end Marks.N42
