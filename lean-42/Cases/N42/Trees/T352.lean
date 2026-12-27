import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 836bb5be441cd935

namespace Marks.N42

def u352 : List (List Nat) := [[6, 19, 25],
    [0, 18, 35],
    [8, 29, 30],
    [2, 10, 34],
    [9, 13, 29],
    [2, 20, 27],
    [6, 11, 21],
    [1, 2, 43],
    [0, 13, 23],
    [2, 11, 21],
    [1, 2, 21]]

theorem t352 : board.accepts grid128 (include_str "T352.txt") u352 = true := by native_decide

end Marks.N42
