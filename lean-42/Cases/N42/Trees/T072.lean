import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: deffb6c364cee729

namespace Marks.N42

def u072 : List (List Nat) := [[7, 24, 34],
    [1, 28, 31],
    [8, 29, 35],
    [1, 15, 34],
    [13, 15, 19],
    [14, 17, 21],
    [1, 6, 16],
    [6, 7, 33],
    [2, 7, 35],
    [2, 9, 11]]

theorem t072 : board.accepts grid128 (include_str "T072.txt") u072 = true := by native_decide

end Marks.N42
