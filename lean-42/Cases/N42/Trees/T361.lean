import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2aa937374a20361a

namespace Marks.N42

def u361 : List (List Nat) := [[2, 19, 36],
    [6, 19, 29],
    [13, 14, 27],
    [1, 16, 25],
    [14, 16, 24],
    [13, 15, 23],
    [14, 15, 24],
    [9, 19, 23],
    [0, 23, 42],
    [1, 2, 18],
    [14, 15, 21]]

theorem t361 : board.accepts grid128 (include_str "T361.txt") u361 = true := by native_decide

end Marks.N42
