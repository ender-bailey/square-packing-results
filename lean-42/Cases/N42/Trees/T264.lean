import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 28b7537e56e39eeb

namespace Marks.N42

def u264 : List (List Nat) := [[6, 19, 36],
    [2, 20, 23],
    [0, 7, 21]]

theorem t264 : board.accepts grid128 (include_str "T264.txt") u264 = true := by native_decide

end Marks.N42
