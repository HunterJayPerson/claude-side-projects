/* small.c: every two-letter automaton on N <= 6 labelled states, one by one, no shortcuts.
 *
 * For each of the N^(2N) automata this computes, straight from the definitions,
 *   - whether it is synchronizing, by searching the subsets reachable from the full state set
 *     (no pair criterion, no lemma);
 *   - its sink components (minimal non-empty closed sets of states), by brute force over the
 *     reachability relation;
 *   - whether the unique sink, when there is one, is synchronizing as an automaton of its own
 *     (again by the subset search, restricted to the sink);
 * and checks on every automaton:
 *   Lemma 1 (pair criterion):  synchronizing  <=>  every pair of states can be merged;
 *   Lemma 3 (sink lemma):      synchronizing  <=>  exactly one sink, and it is synchronizing.
 * It prints the counts
 *   sync    = A224539(N)                      scc      = A027834(N) (strongly connected)
 *   sc_sync = S(N), strongly connected and synchronizing
 *   by_sink[k] = number of synchronizing automata whose sink has k states
 * which verify.py compares with Theorem 4:  by_sink[k] = C(N,k) S(k) R(N-k,k).
 *
 * Build: cc -O2 -DN=5 -o small5 small.c     Run: ./small5 [parts part]
 * With two arguments only the automata numbered = part (mod parts) are done, and the lines of
 * all parts are to be added (N = 6 has about 2*10^9 automata: an hour, or two half-hour parts).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#ifndef N
#define N 4
#endif

static int a[N], b[N];

/* subset search from S; returns 1 iff some word maps S to a single state */
static int collapses(unsigned S) {
    static unsigned char seen[1u << N];
    static unsigned queue[1u << N];
    memset(seen, 0, sizeof seen);
    int head = 0, tail = 0;
    queue[tail++] = S; seen[S] = 1;
    while (head < tail) {
        unsigned X = queue[head++];
        if ((X & (X - 1)) == 0) return 1;
        unsigned A = 0, B = 0;
        for (unsigned r = X; r; r &= r - 1) { int x = __builtin_ctz(r); A |= 1u << a[x]; B |= 1u << b[x]; }
        if (!seen[A]) { seen[A] = 1; queue[tail++] = A; }
        if (!seen[B]) { seen[B] = 1; queue[tail++] = B; }
    }
    return 0;
}

int main(int argc, char **argv) {
    unsigned long long parts = argc > 2 ? strtoull(argv[1], 0, 10) : 1, part = argc > 2 ? strtoull(argv[2], 0, 10) : 0;
    unsigned long long done = 0;
    unsigned long long total = 1, sync = 0, scc = 0, sc_sync = 0, by_sink[N + 1] = {0};
    unsigned long long lemma1_bad = 0, lemma3_bad = 0;
    for (int i = 0; i < 2 * N; i++) total *= N;
    unsigned full = (1u << N) - 1;
    for (unsigned long long c = part; c < total; c += parts) {
        unsigned long long r = c;
        done++;
        for (int i = 0; i < N; i++) { a[i] = r % N; r /= N; }
        for (int i = 0; i < N; i++) { b[i] = r % N; r /= N; }
        /* reach[x] = set of states reachable from x (including x) */
        unsigned reach[N];
        for (int x = 0; x < N; x++) reach[x] = 1u << x;
        for (int changed = 1; changed;) {
            changed = 0;
            for (int x = 0; x < N; x++) {
                unsigned nr = reach[x] | reach[a[x]] | reach[b[x]];
                if (nr != reach[x]) { reach[x] = nr; changed = 1; }
            }
        }
        /* x lies in a sink iff everything reachable from x can reach x back; the sink is reach[x] */
        int nsinks = 0;
        unsigned sink = 0, in_sinks = 0;
        for (int x = 0; x < N; x++) {
            int back = 1;
            for (unsigned rr = reach[x]; rr; rr &= rr - 1) back &= reach[__builtin_ctz(rr)] >> x & 1;
            if (back && !(in_sinks >> x & 1)) { nsinks++; sink = reach[x]; in_sinks |= reach[x]; }
        }
        int strongly = (nsinks == 1 && sink == full);
        int s = collapses(full);
        /* Lemma 1 */
        int pairs_ok = 1;
        for (int p = 0; p < N && pairs_ok; p++)
            for (int q = p + 1; q < N && pairs_ok; q++) pairs_ok = collapses((1u << p) | (1u << q));
        lemma1_bad += (s != pairs_ok);
        /* Lemma 3 */
        int sink_sync = (nsinks == 1) && collapses(sink);
        lemma3_bad += (s != sink_sync);
        sync += s;
        scc += strongly;
        sc_sync += (s && strongly);
        if (s) by_sink[__builtin_popcount(sink)]++;
    }
    printf("n %d total %llu sync %llu scc %llu sc_sync %llu lemma1_bad %llu lemma3_bad %llu by_sink",
           N, done, sync, scc, sc_sync, lemma1_bad, lemma3_bad);
    for (int k = 1; k <= N; k++) printf(" %llu", by_sink[k]);
    printf("\n");
    return lemma1_bad || lemma3_bad;
}
