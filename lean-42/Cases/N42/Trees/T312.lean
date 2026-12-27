import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 39ba4172e8d079b3

namespace Marks.N42

def u312 : List (List Nat) := [[6, 19, 31],
    [0, 18, 19],
    [6, 24, 27],
    [0, 12, 39],
    [0, 13, 34],
    [0, 22, 37],
    [14, 16, 22],
    [0, 13, 41],
    [2, 20, 21],
    [0, 13, 35],
    [1, 2, 14]]

theorem t312 : board.accepts grid128 (include_str "T312.txt") u312 = true := by native_decide

end Marks.N42
