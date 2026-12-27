import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 32c2eb454821a0db

namespace Marks.N42

def u045 : List (List Nat) := [[6, 15, 31],
    [2, 15, 26],
    [13, 15, 24],
    [0, 10, 19],
    [1, 9, 25],
    [8, 18, 21],
    [1, 17, 23],
    [1, 23, 37],
    [0, 8, 10],
    [0, 24, 39]]

theorem t045 : board.accepts grid128 (include_str "T045.txt") u045 = true := by native_decide

end Marks.N42
