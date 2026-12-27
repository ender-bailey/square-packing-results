import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: aa9d85497ef7fc1b

namespace Marks.N42

def u246 : List (List Nat) := [[7, 23, 26],
    [1, 15, 31],
    [2, 26, 30],
    [15, 19, 24],
    [0, 17, 41],
    [1, 7, 30],
    [1, 23, 40],
    [9, 14, 20],
    [2, 7, 26],
    [0, 2, 39],
    [0, 34, 35]]

theorem t246 : board.accepts grid128 (include_str "T246.txt") u246 = true := by native_decide

end Marks.N42
