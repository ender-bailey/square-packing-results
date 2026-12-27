import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ba8fc50802f4ff63

namespace Marks.N42

def u360 : List (List Nat) := [[6, 12, 27],
    [6, 20, 26],
    [14, 22, 27],
    [6, 9, 34],
    [6, 13, 18],
    [8, 14, 34],
    [7, 20, 25],
    [0, 13, 32],
    [2, 12, 37],
    [2, 6, 10],
    [2, 11, 12]]

theorem t360 : board.accepts grid128 (include_str "T360.txt") u360 = true := by native_decide

end Marks.N42
