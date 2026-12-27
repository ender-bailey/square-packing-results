import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 3bd20bd57dd7dea2

namespace Marks.N42

def u333 : List (List Nat) := [[6, 24, 33],
    [6, 12, 15],
    [2, 13, 28],
    [2, 12, 28],
    [6, 33, 36],
    [1, 34, 37],
    [2, 10, 29],
    [1, 15, 40],
    [2, 14, 24],
    [1, 20, 40],
    [2, 3, 33]]

theorem t333 : board.accepts grid128 (include_str "T333.txt") u333 = true := by native_decide

end Marks.N42
