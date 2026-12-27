import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 980428c33ec4e994

namespace Marks.N42

def u272 : List (List Nat) := [[6, 20, 34],
    [8, 13, 19],
    [1, 11, 28],
    [1, 11, 41],
    [1, 8, 30],
    [0, 7, 17],
    [1, 3, 8],
    [20, 21, 24]]

theorem t272 : board.accepts grid128 (include_str "T272.txt") u272 = true := by native_decide

end Marks.N42
