/* bridge.c: the fixed-point counts that Burnside's lemma needs to connect
 *   A224539(n)  (synchronizing two-letter automata on n labelled states)   and
 *   A230401(n)  (the same up to renaming the states and exchanging the two letters).
 *
 * The group S_n x C_2 acts on pairs of maps (a,b):  (s,0).(a,b) = (s a s^-1, s b s^-1),
 * (s,1).(a,b) = (s b s^-1, s a s^-1).  For one permutation s of each cycle type this program counts,
 * by direct enumeration and a direct test of every automaton,
 *   mode II:  T2(s) = #{ a : a commutes with s^2  and  (a, s a s^-1) is synchronizing }
 *             (the synchronizing automata fixed by (s,1));
 *   mode I :  T1(s) = #{ (a,b) : a and b commute with s, (a,b) synchronizing }
 *             (those fixed by (s,0); only feasible for small n, where it checks the closed formula
 *             used in bridge.py).
 * Nothing is pruned and no automaton is skipped: every candidate is built and tested.
 * (For involutions s the test's work is shared between automata that differ in one value; see
 * involution_slice.  `IIplain` is the unshared loop.)
 *
 * Synchronization test: an automaton is synchronizing iff every pair of states can be merged
 * (README.md, Lemma 1).  The mergeable pairs are found by a backward search from the pairs a letter merges.
 * selftest mode compares this test with a breadth-first search over subsets of states.
 *
 * Build:  cc -O3 -DN=10 -o bridge10 bridge.c
 * Run:    ./bridge10 list              one line per cycle type:  index  class-size  type
 *         ./bridge10 II idx [mod rem]  T2 for cycle type idx (optionally only the slices of the
 *                                      enumeration with first digit = rem mod `mod`)
 *         ./bridge10 IIplain idx [mod rem]   the same without the shared work
 *         ./bridge10 I idx             T1 for cycle type idx
 *         ./bridge10 selftest
 * Output of II / I: lines "II n idx first-digit count tested sc-count", summed by bridge.py;
 * sc-count is the number of those counted that are also strongly connected.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#ifndef N
#define N 6
#endif
#define NP (N * (N - 1) / 2)

static int IDX[N][N], PA[NP + 1], PB[NP + 1];
static uint64_t ALLP;

static void init_pairs(void) {
    int k = 0;
    for (int p = 0; p < N; p++)
        for (int q = p + 1; q < N; q++) { PA[k] = p; PB[k] = q; IDX[p][q] = IDX[q][p] = k++; }
    ALLP = NP == 0 ? 0 : (NP == 64 ? ~0ull : ((1ull << NP) - 1));
}

/* 1 iff the automaton with letters a, b is synchronizing */
static inline int is_sync(const int *a, const int *b) {
    uint64_t pred[NP + 1];                        /* pred[f] = pairs that one letter sends to pair f */
    uint64_t M = 0;                               /* pairs known to be mergeable */
    for (int e = 0; e < NP; e++) pred[e] = 0;
    for (int e = 0; e < NP; e++) {
        int p = PA[e], q = PB[e];
        if (a[p] == a[q] || b[p] == b[q]) M |= 1ull << e;      /* merged by one letter */
        else { pred[IDX[a[p]][a[q]]] |= 1ull << e; pred[IDX[b[p]][b[q]]] |= 1ull << e; }
    }
    for (uint64_t todo = M; todo;) {              /* backward search from the merged pairs */
        int e = __builtin_ctzll(todo);
        todo &= todo - 1;
        uint64_t k = pred[e] & ~M;
        M |= k; todo |= k;
    }
    return M == ALLP;
}

/* 1 iff the automaton is strongly connected: every state is reachable from state 0, and state 0
   from every state */
static inline int is_sc(const int *a, const int *b) {
    unsigned full = (1u << N) - 1, R = 1, todo = 1, pre[N];
    while (todo) {
        int x = __builtin_ctz(todo);
        todo &= todo - 1;
        unsigned nw = ((1u << a[x]) | (1u << b[x])) & ~R;
        R |= nw; todo |= nw;
    }
    if (R != full) return 0;
    for (int x = 0; x < N; x++) pre[x] = 0;
    for (int x = 0; x < N; x++) { pre[a[x]] |= 1u << x; pre[b[x]] |= 1u << x; }
    R = 1; todo = 1;
    while (todo) {
        int x = __builtin_ctz(todo);
        todo &= todo - 1;
        unsigned nw = pre[x] & ~R;
        R |= nw; todo |= nw;
    }
    return R == full;
}

/* independent test for the selftest: search the subsets reachable from the full set */
static int is_sync_subsets(const int *a, const int *b) {
    static unsigned char seen[1u << N];
    static unsigned queue[1u << N];
    memset(seen, 0, sizeof seen);
    unsigned full = (1u << N) - 1;
    int head = 0, tail = 0;
    queue[tail++] = full; seen[full] = 1;
    while (head < tail) {
        unsigned S = queue[head++];
        if ((S & (S - 1)) == 0) return 1;
        for (int l = 0; l < 2; l++) {
            const int *f = l ? b : a;
            unsigned T = 0;
            for (unsigned r = S; r; r &= r - 1) T |= 1u << f[__builtin_ctz(r)];
            if (!seen[T]) { seen[T] = 1; queue[tail++] = T; }
        }
    }
    return 0;
}

/* ---- cycle types ---- */
static int parts[1024][N + 1], nparts[1024], ntypes;
static void gen_parts(int left, int maxp, int *cur, int len) {
    if (left == 0) { memcpy(parts[ntypes], cur, sizeof(int) * len); nparts[ntypes++] = len; return; }
    for (int p = (left < maxp ? left : maxp); p >= 1; p--) { cur[len] = p; gen_parts(left - p, p, cur, len + 1); }
}
static void perm_of_type(int t, int *s) {
    int x = 0;
    for (int i = 0; i < nparts[t]; i++) {
        int l = parts[t][i];
        for (int j = 0; j < l; j++) s[x + j] = x + (j + 1) % l;
        x += l;
    }
}
static unsigned long long class_size(int t) {
    unsigned long long z = 1, f = 1;
    for (int i = 2; i <= N; i++) f *= i;
    for (int i = 0; i < nparts[t];) {
        int j = i, m = 0;
        while (j < nparts[t] && parts[t][j] == parts[t][i]) { j++; m++; z *= parts[t][i] * (unsigned long long)m; }
        i = j;
    }
    return f / z;
}

/* ---- maps commuting with a permutation t: free choice on one point of each cycle ---- */
static int n_orb, orb_rep[N], orb_len[N], n_allowed[N], allowed[N][N], plen[N];
static void setup_commuting(const int *t) {
    int seen[N];
    memset(seen, 0, sizeof seen);
    for (int x = 0; x < N; x++) { int l = 0, y = x; do { y = t[y]; l++; } while (y != x); plen[x] = l; }
    n_orb = 0;
    for (int x = 0; x < N; x++) {
        if (seen[x]) continue;
        for (int y = x; !seen[y]; y = t[y]) seen[y] = 1;
        orb_rep[n_orb] = x; orb_len[n_orb] = plen[x];
        n_allowed[n_orb] = 0;
        for (int y = 0; y < N; y++) if (plen[x] % plen[y] == 0) allowed[n_orb][n_allowed[n_orb]++] = y;
        n_orb++;
    }
}
/* write the map given by digits dig[] (one choice per cycle of t) into a[] */
static inline void build_map(const int *t, const int *dig, int *a) {
    for (int o = 0; o < n_orb; o++) {
        int x = orb_rep[o], y = allowed[o][dig[o]];
        for (int i = 0; i < orb_len[o]; i++) { a[x] = y; x = t[x]; y = t[y]; }
    }
}
static int next_digits(int *dig, int from) {      /* odometer over digits from..n_orb-1; 0 when done */
    for (int o = n_orb - 1; o >= from; o--) {
        if (++dig[o] < n_allowed[o]) return 1;
        dig[o] = 0;
    }
    return 0;
}

/* ---- mode II when s is an involution (s^2 = identity, so a is ANY map): the same count as the
 * plain loop, organised so that the work for a[0..N-2] is shared by the N choices of a[N-1].
 * With a[N-1] unknown, the arrows of all pairs avoiding state N-1 (letter a) and of all pairs
 * avoiding s(N-1) (letter b = s a s^-1) are known; the pairs mergeable through those alone are
 * found once (M0), and each choice of a[N-1] adds its 2(N-1) arrows and continues the same backward
 * search.  A least fixed point may be computed in any order, so the result is the plain test's.
 * `IIplain` runs the plain loop instead; verify.sh compares the two for every involution, n = 3..8. */
static unsigned long long involution_slice(const int *s, int d0, unsigned long long *tested,
                                           unsigned long long *sc_cnt) {
    int a[N], b[N], L = N - 1, sL = s[L];
    unsigned long long cnt = 0;
    uint64_t pred0[NP + 1], pred[NP + 1];
    for (int i = 0; i < N; i++) a[i] = 0;
    a[0] = d0;
    *tested = 0;
    *sc_cnt = 0;
    for (;;) {
        /* b on every state except sL */
        for (int x = 0; x < L; x++) b[s[x]] = s[a[x]];
        uint64_t M0 = 0;
        for (int e = 0; e < NP; e++) pred0[e] = 0;
        for (int e = 0; e < NP; e++) {
            int p = PA[e], q = PB[e];
            int ka = (p != L && q != L), kb = (p != sL && q != sL);
            if ((ka && a[p] == a[q]) || (kb && b[p] == b[q])) { M0 |= 1ull << e; continue; }
            if (ka) pred0[IDX[a[p]][a[q]]] |= 1ull << e;
            if (kb) pred0[IDX[b[p]][b[q]]] |= 1ull << e;
        }
        for (uint64_t todo = M0; todo;) {
            int e = __builtin_ctzll(todo);
            todo &= todo - 1;
            uint64_t k = pred0[e] & ~M0;
            M0 |= k; todo |= k;
        }
        for (int v = 0; v < N; v++) {             /* a[L] = v, so b[sL] = s[v] */
            int sv = s[v];
            uint64_t M = M0, todo = 0;
            memcpy(pred, pred0, sizeof(uint64_t) * NP);
            for (int q = 0; q < L; q++) {         /* a-arrows of the pairs {L,q} */
                uint64_t e = 1ull << IDX[L][q];
                if (M & e) continue;
                if (a[q] == v) { M |= e; todo |= e; continue; }
                int f = IDX[v][a[q]];
                if (M >> f & 1) { M |= e; todo |= e; } else pred[f] |= e;
            }
            for (int y = 0; y < N; y++) {         /* b-arrows of the pairs {sL,y} */
                if (y == sL) continue;
                uint64_t e = 1ull << IDX[sL][y];
                if (M & e) continue;
                if (b[y] == sv) { M |= e; todo |= e; continue; }
                int f = IDX[sv][b[y]];
                if (M >> f & 1) { M |= e; todo |= e; } else pred[f] |= e;
            }
            while (todo) {
                int e = __builtin_ctzll(todo);
                todo &= todo - 1;
                uint64_t k = pred[e] & ~M;
                M |= k; todo |= k;
            }
            if (M == ALLP) { cnt++; a[L] = v; b[sL] = sv; *sc_cnt += is_sc(a, b); }
            ++*tested;
        }
        int i = L - 1;                            /* next a[1..L-1] */
        for (; i >= 1; i--) { if (++a[i] < N) break; a[i] = 0; }
        if (i < 1) break;
    }
    return cnt;
}

int main(int argc, char **argv) {
    init_pairs();
    int cur[N + 1];
    gen_parts(N, N, cur, 0);
    if (argc < 2) { fprintf(stderr, "usage: %s list | II idx [mod rem] | I idx | selftest\n", argv[0]); return 2; }
    if (!strcmp(argv[1], "list")) {
        for (int t = 0; t < ntypes; t++) {
            printf("%d %llu", t, class_size(t));
            for (int i = 0; i < nparts[t]; i++) printf(" %d", parts[t][i]);
            printf("\n");
        }
        return 0;
    }
    if (!strcmp(argv[1], "selftest")) {
        /* all automata if N <= 4, else 2,000,000 pseudo-random ones */
        int a[N], b[N];
        unsigned long long tested = 0, nsync = 0, bad = 0;
        if (N <= 4) {
            unsigned long long tot = 1;
            for (int i = 0; i < 2 * N; i++) tot *= N;
            for (unsigned long long c = 0; c < tot; c++) {
                unsigned long long r = c;
                for (int i = 0; i < N; i++) { a[i] = r % N; r /= N; }
                for (int i = 0; i < N; i++) { b[i] = r % N; r /= N; }
                int s1 = is_sync(a, b), s2 = is_sync_subsets(a, b);
                tested++; nsync += s1; bad += s1 != s2;
            }
        } else {
            uint64_t x = 88172645463325252ull;
            for (int it = 0; it < 2000000; it++) {
                for (int i = 0; i < 2 * N; i++) {
                    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
                    (i < N ? a : b)[i % N] = (int)((x >> 20) % N);
                }
                int s1 = is_sync(a, b), s2 = is_sync_subsets(a, b);
                tested++; nsync += s1; bad += s1 != s2;
            }
        }
        printf("selftest n=%d tested=%llu sync=%llu mismatches=%llu\n", N, tested, nsync, bad);
        return bad != 0;
    }
    int t = atoi(argv[2]);
    if (t < 0 || t >= ntypes) { fprintf(stderr, "no such cycle type\n"); return 2; }
    int s[N], sinv[N], tau[N], a[N], b[N], dig[N];
    perm_of_type(t, s);
    for (int x = 0; x < N; x++) sinv[s[x]] = x;
    if (!strcmp(argv[1], "II") || !strcmp(argv[1], "IIplain")) {
        int mod = argc > 4 ? atoi(argv[3]) : 1, rem = argc > 4 ? atoi(argv[4]) : 0;
        int involution = 1;
        for (int x = 0; x < N; x++) { tau[x] = s[s[x]]; involution &= tau[x] == x; }
        setup_commuting(tau);
        for (int d0 = 0; d0 < n_allowed[0]; d0++) {
            if (d0 % mod != rem) continue;
            unsigned long long cnt = 0, tested = 0, sc = 0;
            if (involution && N >= 3 && !strcmp(argv[1], "II")) {
                cnt = involution_slice(s, d0, &tested, &sc);
                printf("II %d %d %d %llu %llu %llu\n", N, t, d0, cnt, tested, sc);
                fflush(stdout);
                continue;
            }
            memset(dig, 0, sizeof dig);
            dig[0] = d0;
            do {
                build_map(tau, dig, a);
                for (int x = 0; x < N; x++) b[s[x]] = s[a[x]];        /* b = s a s^-1 */
                if (is_sync(a, b)) { cnt++; sc += is_sc(a, b); }
                tested++;
            } while (next_digits(dig, 1));
            printf("II %d %d %d %llu %llu %llu\n", N, t, d0, cnt, tested, sc);
            fflush(stdout);
        }
        return 0;
    }
    if (!strcmp(argv[1], "I")) {
        setup_commuting(s);
        unsigned long long nmaps = 1;
        for (int o = 0; o < n_orb; o++) nmaps *= n_allowed[o];
        if (nmaps > 200000) { printf("I %d %d skipped %llu\n", N, t, nmaps); return 0; }
        int (*maps)[N] = malloc(sizeof(int[N]) * nmaps);
        unsigned long long m = 0;
        memset(dig, 0, sizeof dig);
        do { build_map(s, dig, maps[m++]); } while (next_digits(dig, 0));
        unsigned long long cnt = 0, sc = 0;
        for (unsigned long long i = 0; i < m; i++)
            for (unsigned long long j = 0; j < m; j++) {
                int y = is_sync(maps[i], maps[j]);
                cnt += y;
                if (y) sc += is_sc(maps[i], maps[j]);
            }
        printf("I %d %d 0 %llu %llu %llu\n", N, t, cnt, m * m, sc);
        (void)sinv;
        return 0;
    }
    fprintf(stderr, "unknown mode\n");
    return 2;
}
