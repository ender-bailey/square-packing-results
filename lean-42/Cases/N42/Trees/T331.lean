import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 045c0ab317a594e7

namespace Marks.N42

def u331 : List (List Nat) := [[6, 20, 31],
    [0, 18, 41],
    [8, 24, 27],
    [6, 10, 25],
    [14, 19, 27],
    [2, 25, 41],
    [14, 19, 20],
    [6, 13, 17],
    [1, 11, 38],
    [7, 14, 22],
    [8, 9, 20]]

theorem t331 : board.accepts grid128 (include_str "T331.txt") u331 = true := by native_decide

end Marks.N42
