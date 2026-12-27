import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: afad938ea70f88ab

namespace Marks.N42

def u273 : List (List Nat) := [[6, 23, 34],
    [14, 20, 30],
    [9, 19, 21],
    [0, 13, 22],
    [1, 3, 28],
    [2, 10, 27],
    [2, 12, 35],
    [7, 15, 35],
    [0, 7, 20]]

theorem t273 : board.accepts grid128 (include_str "T273.txt") u273 = true := by native_decide

end Marks.N42
