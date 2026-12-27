import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: f5cb7eb4865880e2

namespace Marks.N42

def u175 : List (List Nat) := [[8, 17, 36],
    [1, 17, 26],
    [14, 24, 28],
    [0, 17, 42],
    [8, 18, 22],
    [0, 17, 39],
    [2, 33, 36],
    [14, 16, 23],
    [1, 2, 16],
    [7, 9, 36],
    [7, 8, 9]]

theorem t175 : board.accepts grid128 (include_str "T175.txt") u175 = true := by native_decide

end Marks.N42
