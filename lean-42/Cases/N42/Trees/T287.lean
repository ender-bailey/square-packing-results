import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: f6236fddfb33d142

namespace Marks.N42

def u287 : List (List Nat) := [[6, 21, 36],
    [6, 24, 25],
    [0, 18, 22],
    [7, 14, 27],
    [15, 24, 28],
    [0, 22, 34],
    [1, 10, 24],
    [1, 11, 17],
    [0, 37, 40],
    [0, 6, 8]]

theorem t287 : board.accepts grid128 (include_str "T287.txt") u287 = true := by native_decide

end Marks.N42
