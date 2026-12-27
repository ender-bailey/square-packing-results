import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 88393c5adbdf7fad

namespace Marks.N42

def u186 : List (List Nat) := [[1, 18, 26],
    [7, 21, 33],
    [0, 7, 31],
    [1, 11, 43],
    [0, 15, 30],
    [2, 7, 34],
    [6, 14, 23],
    [7, 9, 29],
    [6, 9, 15],
    [7, 10, 16],
    [1, 21, 23]]

theorem t186 : board.accepts grid128 (include_str "T186.txt") u186 = true := by native_decide

end Marks.N42
