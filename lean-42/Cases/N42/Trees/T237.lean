import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e96ebde6233002f5

namespace Marks.N42

def u237 : List (List Nat) := [[6, 16, 30],
    [7, 17, 26],
    [6, 13, 31],
    [1, 17, 22],
    [8, 17, 19],
    [1, 7, 18],
    [0, 32, 42],
    [0, 29, 41],
    [1, 21, 41],
    [7, 9, 20],
    [2, 37, 38]]

theorem t237 : board.accepts grid128 (include_str "T237.txt") u237 = true := by native_decide

end Marks.N42
