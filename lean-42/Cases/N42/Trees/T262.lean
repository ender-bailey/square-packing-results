import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 8a2f2b5f90c3700a

namespace Marks.N42

def u262 : List (List Nat) := [[6, 19, 33]]

theorem t262 : board.accepts grid128 (include_str "T262.txt") u262 = true := by native_decide

end Marks.N42
