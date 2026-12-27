import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 9688b6e433d68e2b

namespace Marks.N42

def u001 : List (List Nat) := [[8, 22, 34]]

theorem t001 : board.accepts grid128 (include_str "T001.txt") u001 = true := by native_decide

end Marks.N42
