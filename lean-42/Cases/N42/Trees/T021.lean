import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: f0837c646dc45924

namespace Marks.N42

def u021 : List (List Nat) := [[8, 21, 35],
    [6, 8, 29],
    [6, 9, 18],
    [0, 3, 30],
    [2, 16, 30],
    [6, 9, 11],
    [2, 11, 42],
    [2, 28, 33]]

theorem t021 : board.accepts grid128 (include_str "T021.txt") u021 = true := by native_decide

end Marks.N42
