import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a29f1dfdb44805bb

namespace Marks.N42

def u059 : List (List Nat) := [[14, 25, 27],
    [1, 31, 42],
    [0, 38, 41],
    [8, 21, 25],
    [0, 3, 44],
    [7, 23, 25],
    [1, 12, 17],
    [0, 15, 22],
    [7, 9, 22],
    [2, 9, 30]]

theorem t059 : board.accepts grid128 (include_str "T059.txt") u059 = true := by native_decide

end Marks.N42
