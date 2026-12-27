import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0410b5356460d031

namespace Marks.N42

def u088 : List (List Nat) := [[7, 23, 33],
    [2, 18, 28],
    [6, 11, 22],
    [0, 16, 44],
    [1, 29, 41],
    [1, 28, 34],
    [1, 32, 35],
    [19, 21, 23],
    [0, 2, 24],
    [0, 9, 41]]

theorem t088 : board.accepts grid128 (include_str "T088.txt") u088 = true := by native_decide

end Marks.N42
