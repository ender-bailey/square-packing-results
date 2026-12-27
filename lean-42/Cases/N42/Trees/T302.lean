import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: f7b35d3c43068290

namespace Marks.N42

def u302 : List (List Nat) := [[8, 25, 28],
    [0, 18, 43],
    [1, 15, 38],
    [0, 21, 38],
    [7, 16, 33],
    [8, 30, 35],
    [8, 17, 24],
    [0, 23, 40],
    [7, 14, 24],
    [8, 9, 29],
    [0, 7, 9]]

theorem t302 : board.accepts grid128 (include_str "T302.txt") u302 = true := by native_decide

end Marks.N42
