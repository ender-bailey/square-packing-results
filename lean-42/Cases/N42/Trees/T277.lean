import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: d22638551d8ef609

namespace Marks.N42

def u277 : List (List Nat) := [[6, 20, 36],
    [0, 5, 41],
    [0, 5, 32],
    [7, 17, 19],
    [1, 20, 27],
    [0, 13, 20],
    [1, 35, 36],
    [0, 6, 36],
    [2, 11, 13]]

theorem t277 : board.accepts grid128 (include_str "T277.txt") u277 = true := by native_decide

end Marks.N42
