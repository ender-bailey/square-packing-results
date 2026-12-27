import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c5167b1dfc0fa0e1

namespace Marks.N42

def u055 : List (List Nat) := [[6, 15, 38],
    [1, 13, 40],
    [2, 31, 34],
    [2, 25, 37],
    [1, 28, 36],
    [1, 36, 41],
    [6, 7, 22],
    [0, 11, 17],
    [2, 17, 37],
    [6, 7, 27]]

theorem t055 : board.accepts grid128 (include_str "T055.txt") u055 = true := by native_decide

end Marks.N42
