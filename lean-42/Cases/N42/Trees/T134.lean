import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: bbec96d0cca99d15

namespace Marks.N42

def u134 : List (List Nat) := [[6, 13, 32],
    [6, 13, 33],
    [1, 26, 36],
    [2, 18, 21],
    [0, 5, 39],
    [0, 14, 37],
    [1, 9, 22],
    [1, 30, 35],
    [1, 9, 37],
    [21, 22, 23]]

theorem t134 : board.accepts grid128 (include_str "T134.txt") u134 = true := by native_decide

end Marks.N42
