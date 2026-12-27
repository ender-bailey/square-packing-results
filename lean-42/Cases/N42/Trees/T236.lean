import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0ed38d7adbe8c9ec

namespace Marks.N42

def u236 : List (List Nat) := [[1, 14, 26],
    [6, 26, 34],
    [0, 5, 27],
    [0, 14, 30],
    [0, 3, 38],
    [2, 10, 19],
    [0, 15, 19],
    [0, 7, 43],
    [1, 3, 21],
    [1, 3, 12],
    [2, 27, 33]]

theorem t236 : board.accepts grid128 (include_str "T236.txt") u236 = true := by native_decide

end Marks.N42
