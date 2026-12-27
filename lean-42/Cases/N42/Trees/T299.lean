import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 46d19762f76b751d

namespace Marks.N42

def u299 : List (List Nat) := [[6, 25, 33],
    [6, 19, 27],
    [14, 19, 28],
    [19, 22, 23],
    [1, 16, 19],
    [8, 9, 34],
    [1, 3, 17],
    [1, 11, 19],
    [6, 20, 24],
    [0, 6, 39],
    [0, 6, 21]]

theorem t299 : board.accepts grid128 (include_str "T299.txt") u299 = true := by native_decide

end Marks.N42
