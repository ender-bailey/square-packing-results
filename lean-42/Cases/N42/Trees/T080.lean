import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 0be87f1025123dc1

namespace Marks.N42

def u080 : List (List Nat) := [[13, 22, 31],
    [7, 25, 35],
    [2, 18, 20],
    [1, 15, 30],
    [6, 36, 37],
    [0, 33, 43],
    [8, 17, 23],
    [0, 19, 32],
    [1, 21, 33],
    [2, 16, 23]]

theorem t080 : board.accepts grid128 (include_str "T080.txt") u080 = true := by native_decide

end Marks.N42
