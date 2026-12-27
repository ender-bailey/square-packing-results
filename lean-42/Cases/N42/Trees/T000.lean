import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: c87936804af53fea

namespace Marks.N42

def u000 : List (List Nat) := [[7, 22, 36]]

theorem t000 : board.accepts grid128 (include_str "T000.txt") u000 = true := by native_decide

end Marks.N42
