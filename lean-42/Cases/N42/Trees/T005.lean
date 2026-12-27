import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 99a22e03313a4e63

namespace Marks.N42

def u005 : List (List Nat) := [[7, 21, 36]]

theorem t005 : board.accepts grid128 (include_str "T005.txt") u005 = true := by native_decide

end Marks.N42
