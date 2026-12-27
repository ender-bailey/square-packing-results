import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 4461c9d454977e18

namespace Marks.N42

def u155 : List (List Nat) := [[7, 19, 22],
    [6, 10, 19],
    [1, 13, 43],
    [8, 22, 27],
    [7, 10, 22],
    [1, 17, 33],
    [1, 28, 37],
    [13, 24, 26],
    [0, 24, 37],
    [1, 7, 23],
    [0, 1, 14]]

theorem t155 : board.accepts grid128 (include_str "T155.txt") u155 = true := by native_decide

end Marks.N42
