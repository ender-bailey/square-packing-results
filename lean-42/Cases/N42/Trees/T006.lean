import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b2021025b122e55b

namespace Marks.N42

def u006 : List (List Nat) := [[8, 21, 36],
    [0, 9, 10]]

theorem t006 : board.accepts grid128 (include_str "T006.txt") u006 = true := by native_decide

end Marks.N42
