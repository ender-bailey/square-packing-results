import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 250a7c04a6437ab5

namespace Marks.N42

def u278 : List (List Nat) := [[6, 22, 35],
    [1, 18, 41],
    [1, 10, 35],
    [7, 11, 26],
    [1, 34, 38],
    [1, 34, 35],
    [0, 21, 41],
    [2, 22, 36],
    [8, 9, 10]]

theorem t278 : board.accepts grid128 (include_str "T278.txt") u278 = true := by native_decide

end Marks.N42
