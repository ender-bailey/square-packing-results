import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 89743e78589ebeaa

namespace Marks.N42

def u346 : List (List Nat) := [[6, 9, 31],
    [1, 16, 31],
    [0, 13, 38],
    [2, 20, 25],
    [0, 6, 18],
    [0, 10, 40],
    [1, 20, 30],
    [14, 20, 28],
    [8, 9, 25],
    [2, 3, 15],
    [1, 33, 35]]

theorem t346 : board.accepts grid128 (include_str "T346.txt") u346 = true := by native_decide

end Marks.N42
