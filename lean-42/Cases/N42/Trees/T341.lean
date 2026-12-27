import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 761b528023bb2151

namespace Marks.N42

def u341 : List (List Nat) := [[1, 18, 19],
    [8, 25, 26],
    [1, 18, 33],
    [0, 21, 25],
    [2, 14, 18],
    [9, 14, 19],
    [7, 14, 30],
    [7, 31, 34],
    [1, 11, 20],
    [1, 11, 35],
    [7, 14, 35]]

theorem t341 : board.accepts grid128 (include_str "T341.txt") u341 = true := by native_decide

end Marks.N42
