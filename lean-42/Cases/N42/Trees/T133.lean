import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 9fcbc1ab2fb19970

namespace Marks.N42

def u133 : List (List Nat) := [[6, 18, 31],
    [14, 17, 28],
    [1, 9, 36],
    [0, 4, 42],
    [8, 20, 29],
    [2, 17, 36],
    [1, 3, 30],
    [2, 16, 33],
    [0, 8, 42],
    [0, 3, 41]]

theorem t133 : board.accepts grid128 (include_str "T133.txt") u133 = true := by native_decide

end Marks.N42
