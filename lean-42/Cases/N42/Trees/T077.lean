import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 1f029a102ddcc049

namespace Marks.N42

def u077 : List (List Nat) := [[6, 24, 32],
    [6, 9, 24],
    [9, 20, 22],
    [1, 21, 35],
    [1, 15, 27],
    [1, 24, 26],
    [8, 15, 24],
    [0, 1, 29],
    [2, 15, 21],
    [2, 8, 15]]

theorem t077 : board.accepts grid128 (include_str "T077.txt") u077 = true := by native_decide

end Marks.N42
