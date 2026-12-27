import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 8ffa3c6a705d97e4

namespace Marks.N42

def u020 : List (List Nat) := [[7, 23, 36],
    [1, 26, 32],
    [0, 24, 25],
    [1, 16, 40],
    [7, 19, 23],
    [7, 22, 28],
    [7, 21, 29],
    [1, 7, 14]]

theorem t020 : board.accepts grid128 (include_str "T020.txt") u020 = true := by native_decide

end Marks.N42
