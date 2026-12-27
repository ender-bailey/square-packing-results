import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: f43cd85ecd407ecd

namespace Marks.N42

def u256 : List (List Nat) := [[1, 19, 36],
    [0, 25, 41],
    [9, 21, 30],
    [7, 15, 26],
    [2, 19, 20],
    [0, 8, 34],
    [0, 7, 44],
    [0, 1, 26],
    [2, 20, 42],
    [7, 9, 27],
    [2, 8, 21]]

theorem t256 : board.accepts grid128 (include_str "T256.txt") u256 = true := by native_decide

end Marks.N42
