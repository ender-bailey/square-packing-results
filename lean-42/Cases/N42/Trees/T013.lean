import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 603b4f9f265d739d

namespace Marks.N42

def u013 : List (List Nat) := [[6, 22, 36],
    [0, 30, 33],
    [0, 30, 37],
    [1, 29, 36],
    [2, 28, 36],
    [2, 21, 42],
    [1, 2, 41]]

theorem t013 : board.accepts grid128 (include_str "T013.txt") u013 = true := by native_decide

end Marks.N42
