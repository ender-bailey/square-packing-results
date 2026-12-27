import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e7a143793b12dc3a

namespace Marks.N42

def u019 : List (List Nat) := [[19, 22, 25],
    [1, 14, 17],
    [7, 17, 35],
    [1, 21, 34],
    [7, 8, 18],
    [1, 9, 24],
    [0, 27, 34],
    [6, 7, 8]]

theorem t019 : board.accepts grid128 (include_str "T019.txt") u019 = true := by native_decide

end Marks.N42
