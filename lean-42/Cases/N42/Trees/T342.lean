import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 5f652fd24174dd74

namespace Marks.N42

def u342 : List (List Nat) := [[6, 23, 25],
    [0, 12, 26],
    [7, 30, 31],
    [2, 6, 18],
    [2, 12, 20],
    [1, 9, 38],
    [9, 19, 20],
    [1, 11, 29],
    [1, 10, 23],
    [2, 11, 17],
    [7, 14, 21]]

theorem t342 : board.accepts grid128 (include_str "T342.txt") u342 = true := by native_decide

end Marks.N42
