import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: cb31d95868192c0b

namespace Marks.N42

def u004 : List (List Nat) := [[8, 20, 36]]

theorem t004 : board.accepts grid128 (include_str "T004.txt") u004 = true := by native_decide

end Marks.N42
