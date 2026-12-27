import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: da21ec7b3e421ba1

namespace Marks.N42

def u067 : List (List Nat) := [[6, 14, 32],
    [1, 19, 40],
    [1, 10, 34],
    [2, 25, 28],
    [0, 35, 38],
    [2, 33, 38],
    [2, 17, 38],
    [2, 14, 28],
    [0, 11, 41],
    [2, 21, 28]]

theorem t067 : board.accepts grid128 (include_str "T067.txt") u067 = true := by native_decide

end Marks.N42
