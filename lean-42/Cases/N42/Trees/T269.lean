import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: cd1ec80e61b9e56b

namespace Marks.N42

def u269 : List (List Nat) := [[6, 19, 38],
    [0, 13, 19],
    [1, 10, 20],
    [2, 11, 19],
    [1, 10, 11],
    [6, 13, 24]]

theorem t269 : board.accepts grid128 (include_str "T269.txt") u269 = true := by native_decide

end Marks.N42
