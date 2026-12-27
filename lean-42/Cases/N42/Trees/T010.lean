import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 93738e549a74baac

namespace Marks.N42

def u010 : List (List Nat) := [[8, 21, 34],
    [2, 13, 15],
    [1, 8, 13],
    [8, 22, 28],
    [0, 14, 21],
    [0, 21, 39]]

theorem t010 : board.accepts grid128 (include_str "T010.txt") u010 = true := by native_decide

end Marks.N42
