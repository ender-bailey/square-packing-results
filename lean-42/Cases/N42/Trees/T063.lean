import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 680c5fdc262f4bb4

namespace Marks.N42

def u063 : List (List Nat) := [[6, 18, 38],
    [1, 13, 18],
    [8, 23, 30],
    [7, 22, 29],
    [2, 20, 36],
    [1, 23, 28],
    [1, 24, 40],
    [7, 22, 23],
    [0, 3, 11],
    [1, 2, 34]]

theorem t063 : board.accepts grid128 (include_str "T063.txt") u063 = true := by native_decide

end Marks.N42
