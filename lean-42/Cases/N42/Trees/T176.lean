import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: abadcae3bc8d677a

namespace Marks.N42

def u176 : List (List Nat) := [[6, 15, 28],
    [6, 27, 35],
    [2, 26, 36],
    [0, 25, 39],
    [1, 10, 41],
    [1, 4, 32],
    [6, 13, 30],
    [0, 1, 18],
    [1, 2, 28],
    [2, 17, 41],
    [6, 7, 20]]

theorem t176 : board.accepts grid128 (include_str "T176.txt") u176 = true := by native_decide

end Marks.N42
