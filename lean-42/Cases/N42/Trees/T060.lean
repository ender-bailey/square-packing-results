import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 4b6a219e7be62cc3

namespace Marks.N42

def u060 : List (List Nat) := [[6, 18, 29],
    [1, 13, 22],
    [7, 19, 29],
    [0, 26, 40],
    [1, 24, 32],
    [6, 9, 21],
    [0, 11, 37],
    [7, 19, 21],
    [1, 6, 11],
    [7, 9, 19]]

theorem t060 : board.accepts grid128 (include_str "T060.txt") u060 = true := by native_decide

end Marks.N42
