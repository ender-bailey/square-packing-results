import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2ed379b06c200bb8

namespace Marks.N42

def u281 : List (List Nat) := [[8, 25, 34],
    [0, 5, 28],
    [1, 10, 42],
    [7, 11, 34],
    [14, 22, 23],
    [1, 20, 22],
    [20, 21, 22],
    [9, 15, 27],
    [1, 20, 33],
    [0, 7, 14]]

theorem t281 : board.accepts grid128 (include_str "T281.txt") u281 = true := by native_decide

end Marks.N42
