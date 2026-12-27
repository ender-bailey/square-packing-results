import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 32ed2849337978ad

namespace Marks.N42

def u167 : List (List Nat) := [[8, 20, 26],
    [6, 30, 34],
    [0, 31, 43],
    [8, 17, 22],
    [9, 15, 26],
    [0, 11, 44],
    [1, 15, 24],
    [0, 20, 23],
    [0, 8, 11],
    [20, 21, 23],
    [2, 31, 38]]

theorem t167 : board.accepts grid128 (include_str "T167.txt") u167 = true := by native_decide

end Marks.N42
