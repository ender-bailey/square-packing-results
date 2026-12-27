import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: cd181ea0631061b7

namespace Marks.N42

def u062 : List (List Nat) := [[7, 19, 33],
    [8, 10, 26],
    [0, 17, 29],
    [0, 28, 43],
    [1, 12, 37],
    [2, 6, 17],
    [0, 4, 32],
    [2, 9, 22],
    [6, 7, 24],
    [1, 7, 20]]

theorem t062 : board.accepts grid128 (include_str "T062.txt") u062 = true := by native_decide

end Marks.N42
