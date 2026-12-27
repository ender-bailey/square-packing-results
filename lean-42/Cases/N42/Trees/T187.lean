import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 58fe99940b3d857c

namespace Marks.N42

def u187 : List (List Nat) := [[7, 22, 31],
    [2, 31, 32],
    [6, 13, 25],
    [6, 16, 22],
    [7, 29, 34],
    [0, 30, 41],
    [2, 30, 34],
    [15, 20, 21],
    [2, 16, 21],
    [7, 8, 30],
    [2, 3, 7]]

theorem t187 : board.accepts grid128 (include_str "T187.txt") u187 = true := by native_decide

end Marks.N42
