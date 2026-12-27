import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a553ebfcb3a17970

namespace Marks.N42

def u149 : List (List Nat) := [[7, 19, 26],
    [13, 24, 25],
    [13, 17, 20],
    [0, 20, 44],
    [7, 13, 18],
    [2, 17, 22],
    [2, 22, 37],
    [2, 7, 22],
    [1, 3, 35],
    [0, 9, 33],
    [2, 21, 33]]

theorem t149 : board.accepts grid128 (include_str "T149.txt") u149 = true := by native_decide

end Marks.N42
