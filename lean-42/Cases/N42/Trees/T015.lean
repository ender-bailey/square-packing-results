import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 632d4dca92648ec6

namespace Marks.N42

def u015 : List (List Nat) := [[7, 24, 35],
    [2, 18, 29],
    [8, 13, 15],
    [6, 10, 13],
    [7, 21, 22],
    [2, 3, 8],
    [9, 15, 23]]

theorem t015 : board.accepts grid128 (include_str "T015.txt") u015 = true := by native_decide

end Marks.N42
