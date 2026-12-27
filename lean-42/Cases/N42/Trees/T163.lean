import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0a82c5fe62554fb8

namespace Marks.N42

def u163 : List (List Nat) := [[9, 22, 26],
    [0, 20, 35],
    [6, 26, 30],
    [0, 25, 35],
    [0, 9, 26],
    [13, 16, 21],
    [0, 4, 23],
    [6, 7, 30],
    [2, 7, 42],
    [0, 1, 12],
    [2, 7, 8]]

theorem t163 : board.accepts grid128 (include_str "T163.txt") u163 = true := by native_decide

end Marks.N42
