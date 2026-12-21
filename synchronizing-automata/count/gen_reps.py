"""One representative per conjugacy class of maps [n]->[n] (functional graphs up to
isomorphism), each with its class size n!/|Aut|.   python3 gen_reps.py 10 > reps/reps10.txt
Checks: the class sizes sum to n^n, and the number of classes is OEIS A001372(n)."""
import sys
from math import factorial
from itertools import groupby

def build(n):
    trees = []          # index -> (size, children index tuple (nonincreasing), aut)
    by_size = {}        # size -> list of tree indices
    def forests(total, maxidx):
        # nonincreasing tuples of tree indices <= maxidx with sizes summing to total
        if total == 0:
            yield ()
            return
        for i in range(min(maxidx, len(trees) - 1), -1, -1):
            s = trees[i][0]
            if s <= total:
                for rest in forests(total - s, i):
                    yield (i,) + rest
    def mult_aut(items, aut_of):
        a = 1
        for k, g in groupby(items):
            m = len(list(g))
            a *= factorial(m) * aut_of(k) ** m
        return a
    for s in range(1, n + 1):
        new = [(s, f, mult_aut(f, lambda i: trees[i][2])) for f in forests(s - 1, len(trees) - 1)]
        by_size[s] = list(range(len(trees), len(trees) + len(new)))
        trees.extend(new)
    # components: cyclic sequences of trees, canonical = least rotation
    comps = []          # (size, seq, aut)
    def seqs(total):
        if total == 0:
            yield ()
            return
        for i, t in enumerate(trees):
            if t[0] <= total:
                for rest in seqs(total - t[0]):
                    yield (i,) + rest
    for m in range(1, n + 1):
        for q in seqs(m):
            rots = [q[r:] + q[:r] for r in range(len(q))]
            if q != min(rots):
                continue
            aut = sum(1 for r in rots if r == q)
            for i in q:
                aut *= trees[i][2]
            comps.append((m, q, aut))
    def graphs(total, maxidx):
        if total == 0:
            yield ()
            return
        for i in range(min(maxidx, len(comps) - 1), -1, -1):
            if comps[i][0] <= total:
                for rest in graphs(total - comps[i][0], i):
                    yield (i,) + rest
    out = []
    for g in graphs(n, len(comps) - 1):
        aut = mult_aut(g, lambda i: comps[i][2])
        a = [None] * n
        nxt = [0]
        def place(ti, parent_slot):
            me = nxt[0]; nxt[0] += 1
            if parent_slot is not None:
                a[me] = parent_slot
            for c in trees[ti][1]:
                place(c, me)
            return me
        for ci in g:
            roots = [place(ti, None) for ti in comps[ci][1]]
            for k, r in enumerate(roots):
                a[r] = roots[(k + 1) % len(roots)]
        out.append((a, factorial(n) // aut))
    return out

if __name__ == '__main__':
    n = int(sys.argv[1])
    reps = build(n)
    assert sum(s for _, s in reps) == n ** n, "class sizes must sum to n^n"
    A001372 = [None, 1, 3, 7, 19, 47, 130, 343, 951, 2615, 7318, 20491]
    assert len(reps) == A001372[n], len(reps)
    reps.sort(key=lambda r: -r[1])
    for a, s in reps:
        print(' '.join(map(str, a)), s)
