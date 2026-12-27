import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 9576780cb18d05ec

namespace Marks.N42

def u002 : List (List Nat) := [[7, 20, 34]]

theorem t002 : board.accepts grid128 (include_str "T002.txt") u002 = true := by native_decide

end Marks.N42
