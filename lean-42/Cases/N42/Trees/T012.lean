import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e38b10acfae0a31e

namespace Marks.N42

def u012 : List (List Nat) := [[9, 20, 35],
    [0, 6, 38],
    [2, 29, 33],
    [1, 11, 24],
    [2, 10, 23],
    [0, 9, 13]]

theorem t012 : board.accepts grid128 (include_str "T012.txt") u012 = true := by native_decide

end Marks.N42
