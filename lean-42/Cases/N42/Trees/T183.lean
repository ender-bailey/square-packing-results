import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: f954691ce68c3943

namespace Marks.N42

def u183 : List (List Nat) := [[6, 17, 25],
    [2, 18, 27],
    [6, 16, 33],
    [14, 19, 22],
    [0, 27, 43],
    [0, 8, 22],
    [8, 9, 18],
    [1, 6, 27],
    [1, 3, 18],
    [1, 6, 33],
    [2, 35, 36]]

theorem t183 : board.accepts grid128 (include_str "T183.txt") u183 = true := by native_decide

end Marks.N42
