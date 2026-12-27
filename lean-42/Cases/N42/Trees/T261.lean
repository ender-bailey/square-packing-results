import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2d5f64cc37da247b

namespace Marks.N42

def u261 : List (List Nat) := [[6, 19, 32]]

theorem t261 : board.accepts grid128 (include_str "T261.txt") u261 = true := by native_decide

end Marks.N42
