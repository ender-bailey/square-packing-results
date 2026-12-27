import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 38a4e8c9c230c752

namespace Marks.N42

def u082 : List (List Nat) := [[7, 20, 26],
    [1, 26, 30],
    [6, 30, 36],
    [0, 24, 38],
    [6, 33, 35],
    [0, 9, 30],
    [6, 10, 16],
    [0, 15, 42],
    [0, 33, 37],
    [0, 28, 40]]

theorem t082 : board.accepts grid128 (include_str "T082.txt") u082 = true := by native_decide

end Marks.N42
