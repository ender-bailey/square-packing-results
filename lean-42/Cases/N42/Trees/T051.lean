import Cases.N42.Grid128

-- Lake looks at this file only, so it names the text: 27e8107620c5b42e

namespace Marks.N42

def u051 : List (List Nat) := [[6, 25, 35],
    [8, 23, 27],
    [9, 13, 22],
    [0, 17, 19],
    [0, 29, 43],
    [0, 17, 33],
    [7, 18, 21],
    [0, 10, 11],
    [0, 3, 33],
    [2, 9, 23]]

theorem t051 : board.accepts grid128 (include_str "T051.txt") u051 = true := by native_decide

end Marks.N42
