import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: b9eb603602826ae7

namespace Marks.N42

def u177 : List (List Nat) := [[6, 21, 26],
    [0, 14, 36],
    [0, 27, 30],
    [1, 17, 40],
    [1, 27, 36],
    [6, 29, 37],
    [0, 2, 5],
    [19, 20, 24],
    [0, 11, 15],
    [2, 27, 34],
    [7, 8, 21]]

theorem t177 : board.accepts grid128 (include_str "T177.txt") u177 = true := by native_decide

end Marks.N42
