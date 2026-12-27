import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 9277018cea7d048a

namespace Marks.N42

def u311 : List (List Nat) := [[6, 24, 31],
    [8, 13, 36],
    [0, 23, 31],
    [14, 20, 27],
    [1, 34, 42],
    [7, 30, 36],
    [2, 10, 38],
    [7, 16, 29],
    [1, 8, 36],
    [2, 10, 41],
    [7, 15, 21]]

theorem t311 : board.accepts grid128 (include_str "T311.txt") u311 = true := by native_decide

end Marks.N42
