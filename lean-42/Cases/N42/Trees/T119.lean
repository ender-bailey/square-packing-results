import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: dd5a839f17c73569

namespace Marks.N42

def u119 : List (List Nat) := [[9, 19, 31],
    [9, 20, 31],
    [9, 22, 28],
    [1, 21, 26],
    [0, 17, 21],
    [1, 30, 31],
    [1, 17, 25],
    [1, 10, 16],
    [0, 6, 16],
    [7, 28, 35]]

theorem t119 : board.accepts grid128 (include_str "T119.txt") u119 = true := by native_decide

end Marks.N42
