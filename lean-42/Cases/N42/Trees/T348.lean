import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 018f1a9aaa36691b

namespace Marks.N42

def u348 : List (List Nat) := [[7, 13, 36],
    [0, 18, 33],
    [6, 20, 30],
    [0, 5, 26],
    [14, 17, 22],
    [1, 11, 42],
    [2, 20, 22],
    [0, 19, 20],
    [7, 15, 22],
    [2, 20, 24],
    [6, 9, 35]]

theorem t348 : board.accepts grid128 (include_str "T348.txt") u348 = true := by native_decide

end Marks.N42
