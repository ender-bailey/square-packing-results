import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 15104e46df672d38

namespace Marks.N42

def u335 : List (List Nat) := [[1, 19, 35],
    [8, 9, 36],
    [14, 19, 30],
    [0, 12, 41],
    [0, 5, 14],
    [0, 18, 25],
    [2, 10, 28],
    [1, 10, 36],
    [1, 16, 35],
    [1, 20, 37],
    [1, 2, 35]]

theorem t335 : board.accepts grid128 (include_str "T335.txt") u335 = true := by native_decide

end Marks.N42
