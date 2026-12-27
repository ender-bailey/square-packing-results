import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: bea05a1de9d7a432

namespace Marks.N42

def u166 : List (List Nat) := [[13, 18, 19],
    [7, 18, 26],
    [1, 12, 29],
    [1, 13, 29],
    [2, 16, 19],
    [2, 32, 34],
    [2, 15, 36],
    [1, 30, 41],
    [0, 20, 21],
    [1, 7, 11],
    [7, 8, 33]]

theorem t166 : board.accepts grid128 (include_str "T166.txt") u166 = true := by native_decide

end Marks.N42
