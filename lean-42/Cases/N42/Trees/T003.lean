import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2ddbec0d494209b5

namespace Marks.N42

def u003 : List (List Nat) := [[8, 22, 36]]

theorem t003 : board.accepts grid128 (include_str "T003.txt") u003 = true := by native_decide

end Marks.N42
