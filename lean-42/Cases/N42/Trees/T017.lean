import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 93199ef4c73e9005

namespace Marks.N42

def u017 : List (List Nat) := [[7, 25, 33],
    [1, 13, 23],
    [2, 15, 32],
    [0, 5, 33],
    [0, 32, 37],
    [2, 3, 32],
    [7, 28, 34],
    [2, 9, 37]]

theorem t017 : board.accepts grid128 (include_str "T017.txt") u017 = true := by native_decide

end Marks.N42
