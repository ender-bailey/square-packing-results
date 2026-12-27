import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 08c88153b60bd513

namespace Marks.N42

def u009 : List (List Nat) := [[9, 22, 35],
    [2, 23, 27],
    [0, 9, 29],
    [0, 37, 42],
    [1, 9, 14]]

theorem t009 : board.accepts grid128 (include_str "T009.txt") u009 = true := by native_decide

end Marks.N42
