import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 04ca41c1eb172d02

namespace Marks.N42

def u193 : List (List Nat) := [[8, 31, 35],
    [0, 25, 28],
    [6, 13, 34],
    [0, 8, 18],
    [6, 8, 17],
    [0, 8, 35],
    [7, 15, 17],
    [0, 4, 10],
    [0, 7, 40],
    [7, 10, 17],
    [2, 24, 33]]

theorem t193 : board.accepts grid128 (include_str "T193.txt") u193 = true := by native_decide

end Marks.N42
