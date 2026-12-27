import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 739e015ea4472a8b

namespace Marks.N42

def u090 : List (List Nat) := [[6, 30, 31],
    [1, 12, 27],
    [2, 6, 26],
    [1, 2, 31],
    [2, 34, 36],
    [1, 26, 37],
    [0, 7, 10],
    [1, 6, 23],
    [0, 9, 20],
    [15, 20, 23]]

theorem t090 : board.accepts grid128 (include_str "T090.txt") u090 = true := by native_decide

end Marks.N42
