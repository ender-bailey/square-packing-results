import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 32cad52d6544ad60

namespace Marks.N42

def u270 : List (List Nat) := [[6, 19, 34],
    [7, 15, 25],
    [14, 19, 24],
    [2, 11, 36],
    [8, 10, 21],
    [1, 3, 11],
    [8, 14, 21]]

theorem t270 : board.accepts grid128 (include_str "T270.txt") u270 = true := by native_decide

end Marks.N42
