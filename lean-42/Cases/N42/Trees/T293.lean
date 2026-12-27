import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ec815ea17a6d464b

namespace Marks.N42

def u293 : List (List Nat) := [[6, 25, 30],
    [8, 26, 35],
    [19, 20, 22],
    [1, 12, 14],
    [1, 8, 27],
    [0, 20, 43],
    [2, 20, 33],
    [1, 19, 23],
    [8, 14, 23],
    [0, 14, 20]]

theorem t293 : board.accepts grid128 (include_str "T293.txt") u293 = true := by native_decide

end Marks.N42
