import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 62a0a049df9fedd2

namespace Marks.N42

def u266 : List (List Nat) := [[6, 19, 35],
    [2, 14, 21],
    [1, 8, 24]]

theorem t266 : board.accepts grid128 (include_str "T266.txt") u266 = true := by native_decide

end Marks.N42
