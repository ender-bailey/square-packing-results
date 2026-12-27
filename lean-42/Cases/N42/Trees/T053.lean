import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 6a97a622dfc44790

namespace Marks.N42

def u053 : List (List Nat) := [[13, 17, 30],
    [1, 4, 40],
    [7, 24, 27],
    [7, 13, 26],
    [0, 16, 28],
    [1, 3, 24],
    [2, 7, 18],
    [2, 31, 36],
    [8, 9, 27],
    [0, 2, 41]]

theorem t053 : board.accepts grid128 (include_str "T053.txt") u053 = true := by native_decide

end Marks.N42
