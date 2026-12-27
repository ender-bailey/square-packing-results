import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 981560ab91d4e7fc

namespace Marks.N42

def u279 : List (List Nat) := [[6, 21, 32],
    [6, 10, 35],
    [7, 17, 27],
    [7, 15, 31],
    [2, 25, 36],
    [1, 16, 34],
    [2, 24, 38],
    [2, 24, 28],
    [1, 2, 42]]

theorem t279 : board.accepts grid128 (include_str "T279.txt") u279 = true := by native_decide

end Marks.N42
