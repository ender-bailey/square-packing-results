import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 20df16f7c501da60

namespace Marks.N42

def u339 : List (List Nat) := [[6, 22, 26],
    [9, 19, 27],
    [0, 10, 35],
    [2, 10, 26],
    [1, 10, 30],
    [0, 21, 43],
    [14, 23, 24],
    [1, 9, 32],
    [8, 10, 19],
    [1, 11, 13],
    [7, 11, 21]]

theorem t339 : board.accepts grid128 (include_str "T339.txt") u339 = true := by native_decide

end Marks.N42
