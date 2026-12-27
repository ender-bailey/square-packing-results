import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2e528a7faa8653d7

namespace Marks.N42

def u318 : List (List Nat) := [[6, 22, 31],
    [2, 25, 27],
    [1, 18, 31],
    [0, 12, 35],
    [7, 14, 34],
    [2, 20, 32],
    [2, 22, 41],
    [1, 33, 37],
    [9, 15, 19],
    [0, 14, 19],
    [7, 14, 19]]

theorem t318 : board.accepts grid128 (include_str "T318.txt") u318 = true := by native_decide

end Marks.N42
