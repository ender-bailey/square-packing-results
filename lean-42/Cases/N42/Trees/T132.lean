import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a024fbfa99a546ec

namespace Marks.N42

def u132 : List (List Nat) := [[13, 17, 28],
    [7, 8, 34],
    [2, 19, 29],
    [2, 32, 36],
    [1, 12, 21],
    [1, 24, 38],
    [0, 4, 21],
    [1, 24, 25],
    [1, 23, 35],
    [2, 28, 35],
    [0, 6, 7]]

theorem t132 : board.accepts grid128 (include_str "T132.txt") u132 = true := by native_decide

end Marks.N42
