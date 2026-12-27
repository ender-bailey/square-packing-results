import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 5e6c64512a76b990

namespace Marks.N42

def u189 : List (List Nat) := [[1, 14, 31],
    [2, 8, 34],
    [13, 22, 28],
    [1, 7, 38],
    [1, 18, 21],
    [0, 9, 44],
    [8, 18, 24],
    [0, 4, 8],
    [0, 4, 9],
    [7, 8, 16],
    [0, 24, 26]]

theorem t189 : board.accepts grid128 (include_str "T189.txt") u189 = true := by native_decide

end Marks.N42
