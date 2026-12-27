import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: fa0f04299d3d0fc1

namespace Marks.N42

def u093 : List (List Nat) := [[1, 25, 26],
    [13, 24, 30],
    [1, 14, 30],
    [0, 4, 26],
    [0, 28, 32],
    [1, 19, 21],
    [0, 28, 42],
    [0, 3, 42],
    [0, 1, 22],
    [2, 11, 38]]

theorem t093 : board.accepts grid128 (include_str "T093.txt") u093 = true := by native_decide

end Marks.N42
