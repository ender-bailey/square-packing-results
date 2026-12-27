import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6514f4f5aa811a98

namespace Marks.N42

def u310 : List (List Nat) := [[8, 30, 31],
    [0, 10, 26],
    [0, 22, 31],
    [1, 20, 43],
    [0, 6, 25],
    [0, 5, 8],
    [2, 13, 23],
    [1, 21, 22],
    [2, 6, 15],
    [2, 3, 22],
    [1, 8, 21]]

theorem t310 : board.accepts grid128 (include_str "T310.txt") u310 = true := by native_decide

end Marks.N42
