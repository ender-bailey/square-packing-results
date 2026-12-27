import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e0263dd63cdbe2ea

namespace Marks.N42

def u231 : List (List Nat) := [[6, 17, 29],
    [13, 17, 26],
    [7, 24, 31],
    [7, 18, 37],
    [1, 14, 20],
    [6, 9, 17],
    [6, 34, 35],
    [2, 23, 36],
    [0, 3, 10],
    [2, 14, 35],
    [1, 6, 13]]

theorem t231 : board.accepts grid128 (include_str "T231.txt") u231 = true := by native_decide

end Marks.N42
