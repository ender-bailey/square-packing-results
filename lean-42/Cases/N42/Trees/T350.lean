import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 1c687fdfeb46e902

namespace Marks.N42

def u350 : List (List Nat) := [[6, 23, 31],
    [8, 10, 35],
    [14, 17, 19],
    [1, 8, 31],
    [1, 38, 41],
    [0, 4, 41],
    [1, 8, 25],
    [6, 13, 26],
    [1, 9, 42],
    [1, 8, 34],
    [9, 14, 15]]

theorem t350 : board.accepts grid128 (include_str "T350.txt") u350 = true := by native_decide

end Marks.N42
