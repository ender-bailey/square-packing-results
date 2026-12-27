import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 9551f242e5b4d363

namespace Marks.N42

def u008 : List (List Nat) := [[7, 22, 33],
    [2, 10, 20],
    [6, 9, 10],
    [7, 23, 29],
    [0, 32, 33]]

theorem t008 : board.accepts grid128 (include_str "T008.txt") u008 = true := by native_decide

end Marks.N42
