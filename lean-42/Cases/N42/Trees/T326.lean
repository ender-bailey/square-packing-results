import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: ab8c2fe671b542ad

namespace Marks.N42

def u326 : List (List Nat) := [[6, 22, 25],
    [0, 20, 31],
    [0, 10, 31],
    [6, 11, 38],
    [0, 10, 38],
    [0, 21, 44],
    [2, 13, 14],
    [1, 11, 16],
    [1, 32, 33],
    [0, 21, 28],
    [2, 23, 35]]

theorem t326 : board.accepts grid128 (include_str "T326.txt") u326 = true := by native_decide

end Marks.N42
