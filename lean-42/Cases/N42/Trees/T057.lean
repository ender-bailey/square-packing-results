import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: a026713b36f56b66

namespace Marks.N42

def u057 : List (List Nat) := [[9, 26, 31],
    [13, 23, 29],
    [0, 24, 31],
    [1, 22, 40],
    [0, 27, 36],
    [1, 20, 42],
    [7, 13, 29],
    [2, 9, 25],
    [8, 10, 14],
    [0, 2, 42]]

theorem t057 : board.accepts grid128 (include_str "T057.txt") u057 = true := by native_decide

end Marks.N42
