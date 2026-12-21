"""Exact total from the per-class output of count.c:  python3 total.py N reps/repsN.txt out1 [out2 ...]
Prints the number of non-synchronizing automata, sum of (class size) * (eq + 2 gt), and n^(2n) minus it."""
import sys
n = int(sys.argv[1])
sizes = [int(l.split()[-1]) for l in open(sys.argv[2])]
seen = {}
nodes = 0
for f in sys.argv[3:]:
    for l in open(f):
        r, eq, gt, nd = map(int, l.split())
        assert r not in seen, r
        seen[r] = eq + 2 * gt; nodes += nd
missing = [r for r in range(len(sizes)) if r not in seen]
assert not missing, "missing classes: %d (first %s)" % (len(missing), missing[:5])
ns = sum(sizes[r] * c for r, c in seen.items())
print("n", n, "classes", len(sizes), "nonsync", ns, "sync", n ** (2 * n) - ns, "nodes", nodes)
