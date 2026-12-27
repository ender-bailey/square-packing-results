import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c1aa332644401bab

namespace Marks.N42

def u210 : List (List Nat) := [[6, 26, 27],
    [1, 22, 25],
    [1, 13, 30],
    [6, 27, 33],
    [7, 20, 29],
    [0, 31, 35],
    [0, 31, 33],
    [0, 3, 24],
    [0, 7, 29],
    [2, 9, 17],
    [7, 9, 14]]

theorem t210 : board.accepts grid128 (include_str "T210.txt") u210 = true := by native_decide

end Marks.N42
