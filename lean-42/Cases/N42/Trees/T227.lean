import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 832ab79c1e66bd29

namespace Marks.N42

def u227 : List (List Nat) := [[13, 22, 30],
    [7, 14, 26],
    [0, 27, 38],
    [0, 12, 20],
    [7, 18, 22],
    [1, 22, 27],
    [14, 15, 19],
    [1, 27, 35],
    [6, 35, 37],
    [14, 15, 16],
    [0, 11, 14]]

theorem t227 : board.accepts grid128 (include_str "T227.txt") u227 = true := by native_decide

end Marks.N42
