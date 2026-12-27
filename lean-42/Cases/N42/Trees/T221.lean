import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 709e9c58eb8d0efc

namespace Marks.N42

def u221 : List (List Nat) := [[9, 26, 30],
    [2, 19, 35],
    [0, 12, 19],
    [0, 28, 38],
    [2, 34, 38],
    [1, 11, 27],
    [1, 26, 35],
    [0, 9, 12],
    [2, 26, 33],
    [2, 9, 20],
    [8, 15, 21]]

theorem t221 : board.accepts grid128 (include_str "T221.txt") u221 = true := by native_decide

end Marks.N42
