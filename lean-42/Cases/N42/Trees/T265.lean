import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: eec616f9086922f4

namespace Marks.N42

def u265 : List (List Nat) := [[8, 24, 35],
    [2, 3, 34],
    [1, 2, 9]]

theorem t265 : board.accepts grid128 (include_str "T265.txt") u265 = true := by native_decide

end Marks.N42
