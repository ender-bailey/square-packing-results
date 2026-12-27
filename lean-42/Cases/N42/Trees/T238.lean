import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 786ee744c176da88

namespace Marks.N42

def u238 : List (List Nat) := [[6, 21, 25],
    [1, 25, 27],
    [2, 19, 32],
    [2, 20, 38],
    [14, 21, 30],
    [1, 3, 40],
    [2, 17, 42],
    [13, 14, 21],
    [0, 16, 37],
    [1, 3, 9],
    [2, 7, 14]]

theorem t238 : board.accepts grid128 (include_str "T238.txt") u238 = true := by native_decide

end Marks.N42
