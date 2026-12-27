import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 10467387f99a78cc

namespace Marks.N42

def u263 : List (List Nat) := [[8, 23, 34],
    [0, 7, 15]]

theorem t263 : board.accepts grid128 (include_str "T263.txt") u263 = true := by native_decide

end Marks.N42
