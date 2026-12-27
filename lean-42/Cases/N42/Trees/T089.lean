import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b1376830dae55cde

namespace Marks.N42

def u089 : List (List Nat) := [[6, 14, 34],
    [0, 25, 26],
    [0, 7, 25],
    [1, 26, 34],
    [6, 11, 19],
    [6, 7, 36],
    [0, 10, 17],
    [1, 12, 34],
    [6, 7, 34],
    [0, 3, 8]]

theorem t089 : board.accepts grid128 (include_str "T089.txt") u089 = true := by native_decide

end Marks.N42
