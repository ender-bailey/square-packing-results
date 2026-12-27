import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 23e0c6737553ca56

namespace Marks.N42

def u064 : List (List Nat) := [[8, 17, 31],
    [2, 12, 13],
    [13, 14, 22],
    [2, 13, 24],
    [1, 7, 22],
    [0, 19, 24],
    [1, 8, 12],
    [1, 20, 23],
    [2, 6, 33],
    [7, 9, 33]]

theorem t064 : board.accepts grid128 (include_str "T064.txt") u064 = true := by native_decide

end Marks.N42
