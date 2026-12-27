import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: aa163501919c446d

namespace Marks.N42

def u039 : List (List Nat) := [[6, 18, 37],
    [6, 17, 33],
    [1, 7, 43],
    [1, 13, 20],
    [1, 2, 25],
    [7, 16, 24],
    [0, 6, 19],
    [7, 11, 19],
    [6, 7, 37],
    [1, 7, 13]]

theorem t039 : board.accepts grid128 (include_str "T039.txt") u039 = true := by native_decide

end Marks.N42
