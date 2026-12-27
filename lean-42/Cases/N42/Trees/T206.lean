import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a1a7fbdeff8faf1c

namespace Marks.N42

def u206 : List (List Nat) := [[6, 14, 33],
    [0, 15, 38],
    [13, 16, 26],
    [0, 17, 44],
    [7, 13, 30],
    [0, 12, 23],
    [2, 21, 26],
    [0, 11, 34],
    [2, 9, 13],
    [0, 3, 21],
    [0, 1, 20]]

theorem t206 : board.accepts grid128 (include_str "T206.txt") u206 = true := by native_decide

end Marks.N42
