import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: f0160a7d24b356a7

namespace Marks.N42

def u091 : List (List Nat) := [[6, 15, 36],
    [7, 17, 36],
    [0, 25, 34],
    [0, 17, 35],
    [7, 23, 30],
    [0, 7, 30],
    [0, 9, 43],
    [7, 8, 22],
    [0, 7, 23],
    [0, 23, 35]]

theorem t091 : board.accepts grid128 (include_str "T091.txt") u091 = true := by native_decide

end Marks.N42
