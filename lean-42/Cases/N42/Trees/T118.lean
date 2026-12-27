import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 2580ea56f9279206

namespace Marks.N42

def u118 : List (List Nat) := [[0, 25, 27],
    [6, 22, 30],
    [6, 31, 33],
    [15, 19, 22],
    [0, 5, 21],
    [0, 9, 19],
    [1, 9, 27],
    [8, 15, 22],
    [2, 7, 11],
    [0, 7, 37]]

theorem t118 : board.accepts grid128 (include_str "T118.txt") u118 = true := by native_decide

end Marks.N42
