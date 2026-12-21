"""Checks that need no long computation.   python3 verify.py     (exit status 0 iff all pass)

1. Theorem 4 against the exhaustive counts of small.c (runs/small.txt), term by term:
       #{synchronizing automata on n states whose sink has k states} = C(n,k) S(k) R(n-k,k).
2. The class-representative files ../count/reps/reps<n>.txt: the maps are pairwise non-isomorphic, there are
   A001372(n) of them, each class size is n!/|Aut| (recomputed here from the map itself), and the
   sizes sum to n^n.  So each file is a complete set of representatives with correct weights.
3. The n = 10 total recomputed from the per-class output of the search (../count/runs/n10.*.out):
       sum over classes of size * (eq + 2 gt)  =  10^20 - A224539(10),
   and the five single classes that brute.c recounted over all 10^10 second letters.
4. The tables of the write-up: S(n) and the non-synchronizing strongly connected counts.
"""
import os, sys
from math import comb, factorial
from functools import lru_cache
from collections import Counter

here = os.path.dirname(os.path.abspath(__file__))
top = os.path.dirname(here)

A224539 = [None, 1, 12, 549, 51520, 8063385, 1871446896, 601638072973, 255671277549696,
           138789867249499185, 93728614522499372800]
A027834 = [None, 1, 9, 296, 20958, 2554344, 474099840, 124074010080, 43429847756400,
           19565965561887360, 11018376449767451520]
A001372 = [1, 1, 3, 7, 19, 47, 130, 343, 951, 2615, 7318]
ok = True


def check(cond, what):
    global ok
    print(('  ok    ' if cond else '  FAIL  ') + what)
    ok &= bool(cond)


@lru_cache(None)
def F(s, k, j):
    """Ways to choose both transitions of s states, with values among those s states, k target
    states and j dead states, so that each of the s states can reach a target state."""
    tot = (s + k + j) ** (2 * s)
    for i in range(1, s + 1):
        tot -= comb(s, i) * (i + j) ** (2 * i) * F(s - i, k, j + i)
    return tot


def R(m, k):
    return F(m, k, 0)


# strongly connected synchronizing automata, by inverting Theorem 4
S = [None]
for n in range(1, 11):
    S.append(A224539[n] - sum(comb(n, k) * S[k] * R(n - k, k) for k in range(1, n)))

print("1. Theorem 4 against exhaustive enumeration (small.c)")
small = os.path.join(os.environ.get('VERIFY_RUNS', os.path.join(here, 'runs')), 'small.txt')
lines = list(open(small))
if os.path.exists(small.replace('small.txt', 'small6.txt')):      # written by `verify.sh small6`
    lines += list(open(small.replace('small.txt', 'small6.txt')))
acc = {}                                  # n -> summed counts (a run may be split into parts)
for line in lines:
    w = line.split()
    n = int(w[1])
    vals = list(map(int, w[3:14:2])) + list(map(int, w[w.index('by_sink') + 1:]))
    acc[n] = [x + y for x, y in zip(acc[n], vals)] if n in acc else vals
seen_n = sorted(acc)
for n in seen_n:
    total, sync, scc, sc_sync, bad1, bad3 = acc[n][:6]
    by_sink = acc[n][6:]
    good = (total == n ** (2 * n) and sync == A224539[n] and scc == A027834[n]
            and sc_sync == S[n] and bad1 == 0 and bad3 == 0
            and all(by_sink[k - 1] == comb(n, k) * S[k] * R(n - k, k) for k in range(1, n + 1)))
    check(good, "n = %d: all %d automata; Lemmas 1 and 3 hold on each; counts by sink size match" % (n, total))
check(seen_n[:5] == [1, 2, 3, 4, 5], "small.c was run for n = 1..%d" % max(seen_n))


def canon(a):
    """(canonical form, |Aut|) of the functional graph of the map a (a list)."""
    n = len(a)
    x_cyc = set()
    for x in range(n):
        y = x
        for _ in range(n):
            y = a[y]
        x_cyc.add(y)                      # after n steps every orbit is on its cycle
    kids = [[] for _ in range(n)]
    for x in range(n):
        if x not in x_cyc:
            kids[a[x]].append(x)

    def tree(v):
        subs = sorted(tree(c) for c in kids[v])
        aut = 1
        for (code, au), m in Counter(subs).items():
            aut *= factorial(m) * au ** m
        return ('(' + ''.join(c for c, _ in subs) + ')', aut)

    comps, done = [], set()
    for x in sorted(x_cyc):
        if x in done:
            continue
        cyc, y = [], x
        while y not in done:
            done.add(y); cyc.append(y); y = a[y]
        roots = [tree(v) for v in cyc]
        codes = [c for c, _ in roots]
        rots = [codes[r:] + codes[:r] for r in range(len(codes))]
        best = min(rots)
        aut = sum(1 for r in rots if r == codes)
        for _, au in roots:
            aut *= au
        comps.append(('[' + ''.join(best) + ']', aut))
    comps.sort()
    aut = 1
    for (code, au), m in Counter(comps).items():
        aut *= factorial(m) * au ** m
    return ''.join(c for c, _ in comps), aut


print("2. Class representatives of maps under conjugation")
sizes = {}
for n in range(2, 11):
    forms, tot, good, sz = set(), 0, True, []
    for line in open(os.path.join(top, 'count', 'reps', 'reps%d.txt' % n)):
        w = list(map(int, line.split()))
        a, size = w[:n], w[n]
        c, aut = canon(a)
        good &= size * aut == factorial(n) and c not in forms and all(0 <= v < n for v in a)
        forms.add(c); tot += size; sz.append(size)
    sizes[n] = sz
    check(good and len(forms) == A001372[n] and tot == n ** n,
          "reps%d.txt: %d pairwise non-isomorphic maps, sizes n!/|Aut|, summing to %d^%d" % (n, len(forms), n, n))

print("3. Totals from the per-class output of the search")
for n, files in ((9, ['count/runs/n9.out']),
                 (10, ['count/runs/n10.0.out', 'count/runs/n10.1.out'])):
    seen = {}
    for f in files:
        for line in open(os.path.join(top, f)):
            w = line.split()
            assert len(w) == 4 and int(w[0]) not in seen, (f, line)
            seen[int(w[0])] = int(w[1]) + 2 * int(w[2])
    if n == 10:
        both = {}
        for f in files:
            for line in open(os.path.join(top, f)):
                w = line.split()
                both[int(w[0])] = (int(w[1]), int(w[2]))
        brute = [tuple(map(int, l.split())) for l in open(os.path.join(here, 'runs', 'brute10.txt'))]
        check(len(brute) == 5 and all(both[r] == (eq, gt) for r, eq, gt in brute),
              "n = 10: the five classes recounted by brute force (brute.c) match the search: "
              + ', '.join(str(r) for r, _, _ in brute))
    complete = sorted(seen) == list(range(len(sizes[n])))
    ns = sum(sizes[n][r] * c for r, c in seen.items())
    check(complete and n ** (2 * n) - ns == A224539[n],
          "n = %d: %d classes, non-synchronizing %d, synchronizing %d" % (n, len(seen), ns, n ** (2 * n) - ns))

print("4. Tables")
print("   n | A224539(n) synchronizing | not synchronizing | S(n) str. conn. sync. | str. conn. not sync. | /(n-1)!")
for n in range(1, 11):
    scns = A027834[n] - S[n]
    assert S[n] > 0 and scns >= 0 and S[n] % factorial(n - 1) == 0 and scns % factorial(n - 1) == 0
    print("  %2d | %d | %d | %d | %d | %d" % (n, A224539[n], n ** (2 * n) - A224539[n], S[n], scns, scns // factorial(n - 1)))

print("\nALL PASS" if ok else "\nFAILURES")
sys.exit(0 if ok else 1)
