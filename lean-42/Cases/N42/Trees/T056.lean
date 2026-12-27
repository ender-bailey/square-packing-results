import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 017b559c4a2c1b23

namespace Marks.N42

def u056 : List (List Nat) := [[7, 23, 34],
    [1, 14, 18],
    [0, 17, 32],
    [0, 13, 27],
    [0, 24, 30],
    [0, 4, 11],
    [0, 19, 33],
    [2, 16, 17],
    [0, 11, 24],
    [0, 3, 9]]

theorem t056 : board.accepts grid128 (include_str "T056.txt") u056 = true := by native_decide

end Marks.N42
