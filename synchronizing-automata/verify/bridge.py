"""The Burnside bridge between the labelled count A224539 and the unlabelled count A230401.

    A230401(n) * 2 * n!  =  sum over g in S_n x C_2 of  #{synchronizing automata fixed by g}

The identity contributes A224539(n).  Every other term is computed here without using A224539(n):
  g = (s, 0), s != 1:  Sync(f) * E(s), f = number of fixed points of s  (README.md, Lemma 7);
                        E(s) by the recurrence below; checked against direct enumeration
                        (bridge.c mode I) wherever that is feasible.
  g = (s, 1):          counted directly by bridge.c mode II.
So this DERIVES a(1), a(2), ..., a(10) in turn from A230401(1..10) alone (Kowalski and Szykula,
arXiv:1301.2092, Table 1): the terms a(k), k <= n-2, that Lemma 7 needs are the ones this program
derived itself (DERIVED below), never the typed values under test.
A second bridge does the same for strongly connected synchronizing automata (their fourth column),
where only the symmetries (s, 1) can occur.  The total number of automata up to isomorphism (their
first column) is recomputed as a check that the group action is the one they used.

    python3 bridge.py BINDIR [nmax]     BINDIR holds bridge1 .. bridge10 (see verify.sh)
Slices already present in the runs directory (./runs, or $VERIFY_RUNS) are reused, others are
computed and appended: bridge<n>.II.out, bridge<n>.I.out.  The n = 10 involution slices are read
from bridge10.inv.*.out (about 27 CPU-minutes per cycle type; `verify.sh bridge10` runs them).
"""
import os, subprocess, sys, glob
from math import factorial
from functools import lru_cache
from itertools import combinations

here = os.path.dirname(os.path.abspath(__file__))
runs = os.environ.get('VERIFY_RUNS', os.path.join(here, 'runs'))   # where slices are read and written
A230401 = [None, 1, 4, 51, 1115, 34265, 1318699, 60477844, 3210707626, 193589241468, 13070085476528]
# Kowalski and Szykula, arXiv:1301.2092, Table 1 (n = 2..10; the n = 1 entries are trivial):
# all automata, and strongly connected synchronizing automata, up to the same isomorphism.
KS_TOTAL = [None, 1, 7, 74, 1474, 41876, 1540696, 68343112, 3540691525, 209612916303, 13957423192794]
KS_SC_SYNC = [None, 1, 2, 21, 395, 10180, 322095, 12194323, 536197356, 26904958363, 1516697994964]
# The values under test: a(1..6) from the OEIS entry, a(7..10) as found by the search (count.c).
# They are used ONLY for the final comparison (and for S(n) in bridge 2's comparison column).
A224539 = [None, 1, 12, 549, 51520, 8063385, 1871446896, 601638072973, 255671277549696,
           138789867249499185, 93728614522499372800]


DERIVED = [None]        # DERIVED[n] = a(n) as obtained here from A230401(1..n)


def E(lengths, f):
    """Number of pairs (a, b) of s-equivariant maps defined on the non-fixed points of s, with
    values anywhere, such that every non-fixed point can reach a fixed point.  `lengths` are the
    lengths (>= 2) of the non-trivial cycles of s; f is the number of fixed points."""
    r = len(lengths)

    def c(l, orbs):
        # points an orbit of length l may be sent to inside the orbits `orbs`: those whose own
        # cycle length divides l (the image of one point then determines the rest)
        return sum(lengths[o] for o in orbs if l % lengths[o] == 0)

    @lru_cache(None)
    def G(T, D):
        # T: orbits still to be wired so that each reaches a fixed point; D: orbits that cannot
        total = 1
        for o in T:
            total *= (c(lengths[o], T + D) + f) ** 2
        for k in range(1, len(T) + 1):
            for U in combinations(T, k):          # U = the orbits of T that do NOT reach
                ways = 1
                for o in U:
                    ways *= c(lengths[o], U + D) ** 2
                rest = tuple(o for o in T if o not in U)
                total -= ways * G(rest, tuple(sorted(D + U)))
        return total

    return G(tuple(range(r)), ())


def read_lines(paths, mode):
    out = {}
    for p in paths:
        if not os.path.exists(p):
            continue
        for line in open(p):
            w = line.split()
            if len(w) == 7 and w[0] == mode:
                key = (int(w[2]), int(w[3]))
                assert key not in out, ("duplicate slice", p, line)
                out[key] = (int(w[4]), int(w[5]), int(w[6]))
    return out


def burnside(n, bindir, quiet=False):
    exe = os.path.join(bindir, 'bridge%d' % n)
    types = []
    for line in subprocess.check_output([exe, 'list']).decode().splitlines():
        w = list(map(int, line.split()))
        types.append((w[0], w[1], w[2:]))
    assert sum(cs for _, cs, _ in types) == factorial(n)
    os.makedirs(runs, exist_ok=True)
    f2 = os.path.join(runs, 'bridge%d.II.out' % n)
    f1 = os.path.join(runs, 'bridge%d.I.out' % n)
    inv = sorted(glob.glob(os.path.join(runs, 'bridge%d.inv.*.out' % n)))
    have2 = read_lines([f2] + inv, 'II')
    have1 = read_lines([f1], 'I')
    sum1 = sum2 = sum2sc = all_fixed = 0
    rows = []
    for t, cs, parts in types:
        fixed = sum(1 for p in parts if p == 1)
        nontriv = tuple(p for p in parts if p > 1)
        involution = all(p <= 2 for p in parts)
        # ---- type II: direct enumeration
        if not any(k[0] == t for k in have2):
            if n == 10 and involution:
                raise SystemExit("runs/bridge10.inv.*.out lack cycle type %d: run verify.sh bridge10" % t)
            txt = subprocess.check_output([exe, 'II', str(t)]).decode()
            open(f2, 'a').write(txt)
            have2 = read_lines([f2] + inv, 'II')
        slices = [v for k, v in have2.items() if k[0] == t]
        t2 = sum(v[0] for v in slices)
        t2sc = sum(v[2] for v in slices)
        tested = sum(v[1] for v in slices)
        # every map commuting with s^2 must have been tested: prod over cycles of s^2
        sq = []
        for p in parts:
            sq += [p] if p % 2 else [p // 2, p // 2]
        expect = 1
        for l in sq:
            expect *= sum(m for m in sq if l % m == 0)
        assert tested == expect, ("type II enumeration incomplete", n, t, tested, expect)
        # all automata fixed by (s,1): one per map commuting with s^2; by (s,0): pairs commuting with s
        com = 1
        for l in parts:
            com *= sum(m for m in parts if l % m == 0)
        all_fixed += cs * (com * com + expect)
        # ---- type I: formula, checked by enumeration where bridge.c will do it
        if nontriv:
            t1 = DERIVED[fixed] * E(nontriv, fixed) if fixed else 0
        else:
            t1 = None                             # the identity: the labelled count itself
        if nontriv and n <= 7:
            if not any(k[0] == t for k in have1):
                txt = subprocess.check_output([exe, 'I', str(t)]).decode()
                open(f1, 'a').write(txt)
                have1 = read_lines([f1], 'I')
            assert (t, 0) in have1, ("type I enumeration missing", n, parts)
            if (t, 0) in have1:
                assert have1[(t, 0)][0] == t1, ("type I formula != enumeration", n, parts, have1[(t, 0)], t1)
                # a strongly connected synchronizing automaton has no symmetry (s, 0), s != 1
                assert have1[(t, 0)][2] == 0, ("symmetric strongly connected synchronizing automaton?", n, parts)
        if nontriv:
            sum1 += cs * t1
        sum2 += cs * t2
        sum2sc += cs * t2sc
        rows.append((parts, cs, t1, t2, t2sc))
    identity_t2 = [r[3] for r in rows if not any(p > 1 for p in r[0])][0]
    assert identity_t2 == n ** (n - 1), "a = b synchronizing iff a is a rooted tree: n^(n-1)"
    assert all_fixed == KS_TOTAL[n] * 2 * factorial(n), "all automata up to isomorphism: Harrison's census"
    return sum1, sum2, sum2sc, rows


def strongly_connected_sync(upto):
    """S(k): strongly connected synchronizing automata on k labelled states, from A224539 by
    inverting  A224539(n) = sum_k C(n,k) S(k) R(n-k,k)   (README.md, Theorem 4)."""
    from math import comb

    @lru_cache(None)
    def F(s, k, j):
        tot = (s + k + j) ** (2 * s)
        for i in range(1, s + 1):
            tot -= comb(s, i) * (i + j) ** (2 * i) * F(s - i, k, j + i)
        return tot
    S = [None]
    for n in range(1, upto + 1):
        S.append(A224539[n] - sum(comb(n, k) * S[k] * F(n - k, k, 0) for k in range(1, n)))
    return S


if __name__ == '__main__':
    bindir = sys.argv[1]
    nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    S = strongly_connected_sync(nmax)
    print("Bridge 1: a(n) derived from A230401(1..n) alone, against the values under test")
    print("n | sum over (s,0), s != 1 | sum over (s,1) | 2 n! A230401(n) - both | value under test | agree")
    ok = True
    out2 = []
    for n in range(1, nmax + 1):
        s1, s2, s2sc, rows = burnside(n, bindir)
        derived = A230401[n] * 2 * factorial(n) - s1 - s2
        DERIVED.append(derived)
        agree = derived == A224539[n]
        ok &= agree
        print(n, '|', s1, '|', s2, '|', derived, '|', A224539[n], '|', 'yes' if agree else 'NO')
        d2 = KS_SC_SYNC[n] * 2 * factorial(n) - s2sc
        out2.append((n, s2sc, d2, S[n], d2 == S[n]))
        ok &= d2 == S[n]
    print("\nBridge 2: strongly connected synchronizing automata, from Kowalski-Szykula Table 1")
    print("n | sum over (s,1) | 2 n! KS(n) - sum | S(n) from A224539 by Theorem 4 | agree")
    for n, a, b, c, d in out2:
        print(n, '|', a, '|', b, '|', c, '|', 'yes' if d else 'NO')
    print("\nn = %d by cycle type of s:  type | class size | fixed by (s,0) | fixed by (s,1) | of those strongly connected" % nmax)
    for parts, cs, t1, t2, t2sc in rows:
        print(' ', '.'.join(map(str, parts)), '|', cs, '|', 'A224539(n)' if t1 is None else t1, '|', t2, '|', t2sc)
    print("\nALL AGREE" if ok else "\nMISMATCH")
    sys.exit(0 if ok else 1)
