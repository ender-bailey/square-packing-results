import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c822c44e3be5c126

namespace Marks.N42

def u075 : List (List Nat) := [[1, 26, 31],
    [0, 16, 38],
    [7, 13, 31],
    [2, 17, 31],
    [1, 13, 37],
    [0, 8, 29],
    [1, 11, 33],
    [0, 3, 28],
    [0, 20, 27],
    [7, 13, 21]]

theorem t075 : board.accepts grid128 (include_str "T075.txt") u075 = true := by native_decide

end Marks.N42
