"""Boards: a square container, a number of unit squares, and marks that every unit square covers.

A board file (`boards/NAME.json`) has: `squares`, `side`, `rho` (every unit square has a mark this
close to its centre), `bins` (angle bins in a quarter turn) and `marks`, a list of [x, y]. All
numbers are fractions written as text. Everything else is worked out from these.

board.py rows SQUARES SIDE [BINS] writes `boards/SQUARES.json` with the 45 marks in seven rows, shrunk
about the centre by 0.9995. For any other board write the file yourself.
"""
import json
import math
import sys
from fractions import Fraction as F
from itertools import combinations


class Board:
    def __init__(self, path):
        a = json.load(open(path, encoding='utf8'))
        self.squares, self.bins = int(a['squares']), int(a.get('bins', 64))
        self.side, self.rho = F(a['side']), F(a.get('rho', '99999/200000'))
        self.marks = [(F(x), F(y)) for x, y in a['marks']]
        self.unused = len(self.marks) - self.squares
        self.seats = math.ceil(self.side)                 # so many long chords do not fit on a line
        assert self.unused >= 0 and len(set(self.marks)) == len(self.marks) <= 62
        at = {m: i for i, m in enumerate(self.marks)}
        self.syms = []                                    # ((swap, flip x, flip y), images)
        for f in ((s, x, y) for s in (0, 1) for x in (0, 1) for y in (0, 1)):
            to = [at.get(self.move(f, m)) for m in self.marks]
            if None not in to:
                self.syms.append((f, to))

    def move(self, f, p):
        """As `Board.moveQ` in Lean."""
        x, y = (p[1], p[0]) if f[0] else p
        return (self.side - x if f[1] else x), (self.side - y if f[2] else y)

    def classes(self):
        """Sets of unused marks, one from each class under the symmetries."""
        seen, out = set(), []
        for s in combinations(range(len(self.marks)), self.unused):
            if s not in seen:
                seen.update(tuple(sorted(to[i] for i in s)) for _, to in self.syms)
                out.append(s)
        return out

    def grid(self, bins, den=2048):
        g = [F(round(den * math.tan(math.pi / 4 * k / bins)), den) for k in range(bins + 1)]
        g[0], g[-1] = F(0), F(1)
        return g

    def text(self, bins):
        """The set-up as `lake exe marks` reads it."""
        p = lambda q: f'{q.numerator} {q.denominator}'
        g = self.grid(bins)
        return '\n'.join([str(self.seats), p(self.side), p(self.rho), str(len(self.marks))]
                         + [p(x) + ' ' + p(y) for x, y in self.marks] + [str(len(g))] + [p(a) for a in g]) + '\n'


def rows(squares, side, bins=64, scale=F(9995, 10000)):
    """Seven rows of 6 or 7 marks (Michael Li's kind of board), for sides just below 7."""
    c, half = F(side) / 2, F(7, 2)
    heights = [F(h, 1000) for h in (902, 1768, 2634, 3500, 4366, 5232, 6098)]
    marks = [[str(c + scale * ((F(1, 2) if r % 2 else 1) + i - half)), str(c + scale * (h - half))]
             for r, h in enumerate(heights) for i in range(6 + r % 2)]
    return {'squares': squares, 'side': str(F(side)), 'rho': '99999/200000', 'bins': bins, 'marks': marks}


if __name__ == '__main__':
    assert sys.argv[1] == 'rows'
    n = int(sys.argv[2])
    a = rows(n, sys.argv[3], int(sys.argv[4]) if len(sys.argv) > 4 else 64)
    body = ',\n  '.join(json.dumps(m) for m in a.pop('marks'))
    head = json.dumps(a)[:-1]
    open(f'boards/{n}.json', 'w', newline='\n').write(f'{head}, "marks": [\n  {body}]}}\n')
