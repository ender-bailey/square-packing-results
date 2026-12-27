import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: bf949213c95cbc97

namespace Marks.N42

def u121 : List (List Nat) := [[8, 19, 26],
    [1, 29, 31],
    [6, 28, 34],
    [2, 29, 31],
    [1, 12, 31],
    [6, 8, 11],
    [1, 15, 19],
    [2, 16, 28],
    [0, 11, 40],
    [2, 8, 37]]

theorem t121 : board.accepts grid128 (include_str "T121.txt") u121 = true := by native_decide

end Marks.N42
