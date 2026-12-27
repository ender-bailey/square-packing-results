import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0f67072507bc612d

namespace Marks.N42

def u255 : List (List Nat) := [[8, 23, 31],
    [7, 19, 28],
    [6, 29, 33],
    [1, 13, 17],
    [0, 16, 36],
    [0, 14, 33],
    [0, 27, 40],
    [6, 8, 16],
    [2, 10, 16],
    [2, 15, 35],
    [0, 40, 41]]

theorem t255 : board.accepts grid128 (include_str "T255.txt") u255 = true := by native_decide

end Marks.N42
