import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 7e744d9afa94bd81

namespace Marks.N42

def u116 : List (List Nat) := [[6, 17, 38],
    [8, 13, 18],
    [6, 8, 26],
    [0, 3, 18],
    [1, 6, 43],
    [1, 7, 17],
    [0, 29, 35],
    [6, 13, 19],
    [6, 13, 16],
    [2, 3, 20]]

theorem t116 : board.accepts grid128 (include_str "T116.txt") u116 = true := by native_decide

end Marks.N42
