import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6a4ba6a2134a525f

namespace Marks.N42

def u192 : List (List Nat) := [[14, 25, 29],
    [13, 27, 28],
    [0, 17, 28],
    [0, 22, 44],
    [0, 19, 34],
    [0, 11, 43],
    [0, 3, 16],
    [0, 8, 27],
    [2, 11, 24],
    [0, 7, 24],
    [0, 1, 35]]

theorem t192 : board.accepts grid128 (include_str "T192.txt") u192 = true := by native_decide

end Marks.N42
