import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ebfb2eb586baa04f

namespace Marks.N42

def u239 : List (List Nat) := [[1, 31, 32],
    [8, 18, 36],
    [1, 14, 32],
    [0, 6, 32],
    [0, 20, 36],
    [6, 8, 24],
    [2, 14, 16],
    [2, 17, 21],
    [0, 14, 24],
    [7, 9, 34],
    [7, 8, 23]]

theorem t239 : board.accepts grid128 (include_str "T239.txt") u239 = true := by native_decide

end Marks.N42
