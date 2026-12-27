import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 57b2f55456e5edda

namespace Marks.N42

def u139 : List (List Nat) := [[6, 18, 36],
    [6, 8, 38],
    [6, 14, 30],
    [1, 4, 22],
    [1, 10, 37],
    [0, 3, 36],
    [8, 14, 22],
    [1, 29, 35],
    [1, 15, 21],
    [0, 9, 42],
    [1, 6, 35]]

theorem t139 : board.accepts grid128 (include_str "T139.txt") u139 = true := by native_decide

end Marks.N42
