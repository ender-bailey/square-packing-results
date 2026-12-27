import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b84df2c358fbb764

namespace Marks.N42

def u041 : List (List Nat) := [[7, 20, 35],
    [6, 30, 33],
    [0, 16, 25],
    [1, 30, 33],
    [1, 23, 29],
    [7, 19, 20],
    [0, 24, 40],
    [2, 8, 35],
    [2, 8, 23],
    [0, 35, 41]]

theorem t041 : board.accepts grid128 (include_str "T041.txt") u041 = true := by native_decide

end Marks.N42
