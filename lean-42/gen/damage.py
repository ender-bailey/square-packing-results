"""Damage a good tree in several ways, and see that the checker rejects each one.

damage.py NAME TREE.slim [BINS]: run in `lake`'s folder after `prove.py NAME board`."""
import os
import subprocess
import sys

from board import Board

name, f = sys.argv[1:3]
B = Board(f'boards/{name}.json')
bins = int(sys.argv[3]) if len(sys.argv) > 3 else B.bins
a = list(map(int, open(f).read().split()))
u, t = a[1:1 + a[0]], a[2 + a[0]:]
ops, p = [], 0
while p < len(t):
    c = t[p]
    if c == 0: q = p + 3 + t[p + 2]
    elif c == 1:
        q = p + 5 + t[p + 4]
        q += 1 + t[q]
    elif c in (2, 3): q = p + 4
    elif c == 4: q = p + 2
    else: q = p + 4 + t[p + 3]
    ops.append(t[p:q])
    p = q
used = [i for i in range(len(B.marks)) if i not in u]
at = lambda *kinds: [i for i, o in enumerate(ops) if o[0] in kinds]
ends = at(4, 5)
D = {'unchanged': (u, ops)}
D['cut in half'] = u, ops[:len(ops) // 2]
D['last end missing'] = u, ops[:-1]
D['first end dropped'] = u, ops[:ends[0]] + ops[ends[0] + 1:]
D['a step after the end'] = u, ops + [[4, used[0]]]
D['every overlap step dropped'] = u, [o for o in ops if o[0] != 0]
# Line steps only remove poses, so a tree that closes without them is still a proof: either answer is right here
if at(1): D['every line step dropped'] = u, [o for o in ops if o[0] != 1]
D['ends at once'] = u, [[4, used[0]]]
D['empty'] = u, []
if at(4):
    i = at(4)[0]
    D['another square is dead'] = u, ops[:i] + [[4, next(j for j in used if j != ops[i][1])]] + ops[i + 1:]
    if u: D['an unused mark is dead'] = u, ops[:i] + [[4, u[0]]] + ops[i + 1:]
if at(5):
    i = at(5)[0]
    o = ops[i]
    D['one square too few on a line'] = u, ops[:i] + [[*o[:3], o[3] - 1, *o[4:-1]]] + ops[i + 1:]
    D['a square counted twice'] = u, ops[:i] + [[*o[:-1], o[4]]] + ops[i + 1:]
    D['the line moved by 0.06'] = u, ops[:i] + [[o[0], o[1], o[2] + 10 ** 6, *o[3:]]] + ops[i + 1:]
if at(0) and u:
    D['an unused mark pushes'] = u, [[0, u[0], *o[2:]] if o[0] == 0 else o for o in ops]
if u: D["another case's tree"] = [j for j in used[-len(u):]], ops

out = f'build/{name}/damaged'
os.makedirs(out, exist_ok=True)
files = []
for i, (s, (v, o)) in enumerate(D.items()):
    x = [n for q in o for n in q]
    files.append(f'{out}/{i}.slim')
    open(files[-1], 'w').write(' '.join(map(str, [len(v), *v, len(x), *x])) + '\n')
r = subprocess.run(['lake', 'exe', 'marks', 'check', f'build/{name}/{bins}.txt', *files], capture_output=True, text=True)
lines = [l for l in r.stdout.splitlines() if ' closed ' in l or ' REJECTED ' in l]
assert len(lines) == len(D), r.stdout + r.stderr
wrong = 0
for s, l in zip(D, lines):
    ok = (' closed ' in l) == (s == 'unchanged') or s == 'every line step dropped'
    wrong += not ok
    print('as expected' if ok else 'WRONG', '|', s, '|', l)
sys.exit(wrong > 0)
