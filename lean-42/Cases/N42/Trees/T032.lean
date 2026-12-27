import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c333ef90419eb7d4

namespace Marks.N42

def u032 : List (List Nat) := [[6, 22, 33],
    [6, 17, 23],
    [7, 16, 30],
    [1, 22, 35],
    [0, 17, 24],
    [1, 17, 21],
    [6, 7, 10],
    [2, 11, 29],
    [0, 9, 15]]

theorem t032 : board.accepts grid128 (include_str "T032.txt") u032 = true := by native_decide

end Marks.N42
