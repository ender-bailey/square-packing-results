import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 4c516ed61750f810

namespace Marks.N42

def u029 : List (List Nat) := [[13, 15, 31],
    [13, 17, 21],
    [0, 2, 18],
    [0, 4, 18],
    [1, 29, 37],
    [2, 15, 27],
    [0, 22, 41],
    [2, 30, 38],
    [6, 8, 14]]

theorem t029 : board.accepts grid128 (include_str "T029.txt") u029 = true := by native_decide

end Marks.N42
