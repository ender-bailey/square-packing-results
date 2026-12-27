import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 9dd3a5417cf5b516

namespace Marks.N42

def u084 : List (List Nat) := [[7, 22, 26],
    [6, 29, 34],
    [1, 23, 31],
    [2, 18, 30],
    [8, 19, 24],
    [6, 8, 23],
    [2, 27, 37],
    [2, 15, 20],
    [2, 8, 16],
    [2, 20, 41]]

theorem t084 : board.accepts grid128 (include_str "T084.txt") u084 = true := by native_decide

end Marks.N42
