import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 368b26dee865868c

namespace Marks.N42

def u211 : List (List Nat) := [[7, 26, 29],
    [0, 4, 31],
    [1, 13, 26],
    [7, 17, 31],
    [7, 28, 29],
    [1, 31, 35],
    [19, 20, 21],
    [1, 12, 38],
    [8, 9, 24],
    [6, 7, 29],
    [1, 7, 9]]

theorem t211 : board.accepts grid128 (include_str "T211.txt") u211 = true := by native_decide

end Marks.N42
