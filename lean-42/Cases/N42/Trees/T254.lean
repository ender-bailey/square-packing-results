import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 73ceae2d5050bcc6

namespace Marks.N42

def u254 : List (List Nat) := [[6, 31, 35],
    [6, 14, 25],
    [1, 18, 20],
    [6, 17, 20],
    [6, 16, 20],
    [6, 15, 16],
    [2, 16, 24],
    [0, 6, 10],
    [7, 18, 23],
    [2, 7, 33],
    [0, 9, 21]]

theorem t254 : board.accepts grid128 (include_str "T254.txt") u254 = true := by native_decide

end Marks.N42
