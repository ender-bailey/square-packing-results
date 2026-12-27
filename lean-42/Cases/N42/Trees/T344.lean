import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2ed3dbe729716ef4

namespace Marks.N42

def u344 : List (List Nat) := [[8, 13, 31],
    [14, 15, 27],
    [1, 18, 40],
    [14, 15, 30],
    [8, 14, 35],
    [0, 18, 24],
    [2, 12, 22],
    [0, 40, 43],
    [2, 10, 30],
    [0, 10, 24],
    [0, 21, 34]]

theorem t344 : board.accepts grid128 (include_str "T344.txt") u344 = true := by native_decide

end Marks.N42
