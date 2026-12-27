import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: e17e034196c7582a

namespace Marks.N42

def u271 : List (List Nat) := [[6, 22, 32],
    [8, 14, 18],
    [8, 13, 22],
    [2, 26, 37],
    [1, 10, 14],
    [1, 8, 16],
    [1, 36, 38],
    [0, 22, 28]]

theorem t271 : board.accepts grid128 (include_str "T271.txt") u271 = true := by native_decide

end Marks.N42
