import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: f54e3715b0ade868

namespace Marks.N42

def u079 : List (List Nat) := [[14, 19, 25],
    [6, 21, 22],
    [1, 17, 30],
    [1, 32, 34],
    [0, 10, 41],
    [1, 7, 28],
    [2, 15, 29],
    [1, 11, 21],
    [0, 15, 23],
    [0, 3, 6]]

theorem t079 : board.accepts grid128 (include_str "T079.txt") u079 = true := by native_decide

end Marks.N42
