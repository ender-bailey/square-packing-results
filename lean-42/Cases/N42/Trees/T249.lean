import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 166facf27ec4b17d

namespace Marks.N42

def u249 : List (List Nat) := [[0, 17, 31],
    [7, 13, 25],
    [6, 21, 29],
    [14, 28, 29],
    [6, 13, 28],
    [1, 29, 33],
    [2, 8, 18],
    [2, 30, 33],
    [2, 15, 33],
    [0, 37, 38],
    [1, 2, 7]]

theorem t249 : board.accepts grid128 (include_str "T249.txt") u249 = true := by native_decide

end Marks.N42
