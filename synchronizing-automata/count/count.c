/* count.c: count the NON-synchronizing two-letter automata on N labelled states without visiting
 * them one by one.  README.md, Section 3, states and proves what this program relies on
 * (Lemma 5: classes and image sizes; Lemma 6: rules A to D).
 *
 * The first letter a runs over one representative per conjugacy class of maps (a file written by
 * gen_reps.py).  For each a the program prints
 *     eq = #{b : |image b| = |image a|, (a,b) not synchronizing}
 *     gt = #{b : |image b| > |image a|, (a,b) not synchronizing}
 * and the number of non-synchronizing automata is  sum over classes of (class size) * (eq + 2 gt)
 * (total.py).  Maps with a large image are the expensive first letters for this search, and with
 * this convention they meet few second letters.
 *
 * Search over b, one state at a time:
 *   P = pairs of states not yet known to be mergeable: the largest set of pairs that a letter
 *       neither collapses nor sends outside the set, an unassigned value of b killing nothing.
 *   Rule A: P is closed under a, and a moves every pair onto a pair of a-cyclic states, so if P
 *       holds no cyclic pair, every completion is synchronizing: cut.
 *   Rule B: otherwise take the first live cyclic pair and follow everything reachable from it
 *       under a and the values of b chosen so far.  If that set needs no unassigned value of b,
 *       it is a closed set of pairs that never merge: EVERY completion is non-synchronizing, and
 *       the completions are counted at once, split by image size (inclusion-exclusion table W).
 *   Rules C, D: if it does, branch on a state it needs.  When all live cyclic pairs lie on one
 *       a-cycle of pairs, every pair in the followed set is needed, which rules most values out
 *       before trying; when no value keeps the set alive, the cycle is dropped.
 *   The last free state is handled in a loop (no recursion; most of the work is there).
 * Each b lies under exactly one leaf, so nothing is counted twice.
 *
 * Needs x86-64 with BMI2 (_pext_u64).  N <= 11 (pairs are bits of a 64-bit word).
 * Build: cc -O3 -march=native -DN=10 -o count10 count.c
 * Run:   ./count10 reps/reps10.txt [mod rem [earlier-output-to-skip]]
 * Output: one line per class:  index  eq  gt  nodes
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <immintrin.h>

#ifndef N
#define N 6
#endif
#define NP (N * (N - 1) / 2)
#define FULL ((1u << N) - 1)

static int a[N], b[N];
static int IDX[N][N], PA[NP], PB[NP];
static uint64_t pred[2][NP];
static uint64_t CYC;             /* pairs of a-cyclic states */
static uint64_t ORB[NP];         /* for a cyclic pair: its a-cycle of pairs */
static int sa[NP];               /* a-image of a pair, or -1 if a collapses it */
static uint64_t Weq[N + 1][N + 1], Wgt[N + 1][N + 1]; /* [image so far][free states] */
static uint64_t nodes, acc_eq, acc_gt;
static int K;                    /* image size of a */

static inline uint64_t kill(uint64_t P, uint64_t R) {
    while (R) {
        int e = __builtin_ctzll(R);
        R &= R - 1;
        uint64_t k = (pred[0][e] | pred[1][e]) & P;
        P &= ~k;
        R |= k;
    }
    return P;
}

static uint64_t ADJM[N];        /* pairs containing state u */

static inline unsigned adj(uint64_t P, int u) {
    /* states v with {u,v} in P.  Pair indices containing u increase with v, so pext packs them
       in order of v with u itself left out; reopen the gap at bit u. */
    unsigned m = (unsigned)_pext_u64(P, ADJM[u]);
    return (m & ((1u << u) - 1)) | ((m >> u) << (u + 1));
}

static void rec(uint64_t P, unsigned assigned, unsigned img, int nfree) {
    nodes++;
retry:;
    uint64_t live = P & CYC;
    if (!live) return;
    /* closure of the first live cyclic pair under a and the known part of b */
    int e0 = __builtin_ctzll(live);
    uint64_t seen = 1ull << e0, todo = seen;
    unsigned needmask = 0;
    while (todo) {
        int e = __builtin_ctzll(todo);
        todo &= todo - 1;
        int p = PA[e], q = PB[e];
        uint64_t f = 1ull << sa[e];              /* e is in P, so a does not collapse it */
        if (!(seen & f)) { seen |= f; todo |= f; }
        unsigned un = ((1u << p) | (1u << q)) & ~assigned;
        if (un) { needmask |= un; continue; }
        f = 1ull << IDX[b[p]][b[q]];             /* e is in P, so b[p] != b[q] */
        if (!(seen & f)) { seen |= f; todo |= f; }
    }
    int isz = __builtin_popcount(img);
    if (!needmask) {
        acc_eq += Weq[isz][nfree];
        acc_gt += Wgt[isz][nfree];
        return;
    }
    /* adjv[q]: the values t for which the pair {s,q} would go to a live pair {t, b[q]} */
    unsigned adjv[N];
    for (unsigned qs = assigned; qs; qs &= qs - 1) { int q = __builtin_ctz(qs); adjv[q] = adj(P, b[q]); }
    int single = (live & ~ORB[e0]) == 0;
    int s = -1;
    unsigned allowed = FULL;
    {
        /* Every pair in `seen` must stay alive for this cycle to survive: choose the needed state
           with the fewest values that allow it.  If this is the only live cycle the other values
           are dead ends and are skipped; if not, they are tried too (another cycle may survive). */
        int best = N + 1;
        for (unsigned m = needmask; m; m &= m - 1) {
            int c = __builtin_ctz(m);
            unsigned al = FULL;
            for (unsigned qs = assigned; qs; qs &= qs - 1) {
                int q = __builtin_ctz(qs);
                if (seen >> IDX[c][q] & 1) al &= adjv[q];
            }
            int pc = __builtin_popcount(al);
            if (pc < best) { best = pc; s = c; allowed = al; }
        }
        if (best == 0) {
            /* No value of state s keeps this cycle's set alive, so the cycle dies in every
               completion: drop it now and look at the next live cycle. */
            if (single) return;
            uint64_t R = ORB[e0] & P;
            P = kill(P & ~R, R);
            goto retry;
        }
        if (!single) allowed = FULL;
    }
    if (nfree == 1) {
        /* last state: no need to recurse or to record the new arrows */
        unsigned good = FULL;                    /* values that kill no pair at all */
        for (unsigned qs = assigned; qs; qs &= qs - 1) {
            int q = __builtin_ctz(qs);
            if (P >> IDX[s][q] & 1) good &= adjv[q];
        }
        for (unsigned ts = allowed; ts; ts &= ts - 1) {
            int t = __builtin_ctz(ts);
            int j = isz + !(img >> t & 1);
            if (j < K) continue;
            if (!(good >> t & 1)) {
                nodes++;
                uint64_t nP = P, R = 0;
                for (unsigned qs = assigned; qs; qs &= qs - 1) {
                    int q = __builtin_ctz(qs);
                    uint64_t e = 1ull << IDX[s][q];
                    if ((nP & e) && !(adjv[q] >> t & 1)) { R |= e; nP &= ~e; }
                }
                nP = kill(nP, R);
                /* a pair {s,q} also dies if its new image died just now */
                for (int changed = 1; changed && (nP & CYC);) {
                    changed = 0;
                    for (unsigned qs = assigned; qs; qs &= qs - 1) {
                        int q = __builtin_ctz(qs);
                        uint64_t e = 1ull << IDX[s][q];
                        if ((nP & e) && !(nP >> IDX[t][b[q]] & 1)) { nP = kill(nP & ~e, e); changed = 1; }
                    }
                }
                if (!(nP & CYC)) continue;
            }
            if (j == K) acc_eq++; else acc_gt++;
        }
        return;
    }
    int room = isz + nfree - 1;                  /* image size reachable if t is an old value */
    for (unsigned ts = allowed; ts; ts &= ts - 1) {
        int t = __builtin_ctz(ts);
        unsigned nimg = img | 1u << t;
        if (room + (int)((nimg != img)) < K) continue;
        b[s] = t;
        uint64_t nP = P, R = 0;
        for (unsigned qs = assigned; qs; qs &= qs - 1) {
            int q = __builtin_ctz(qs);
            uint64_t e = 1ull << IDX[s][q];
            if (b[q] == t) { R |= e & nP; nP &= ~e; }
            else {
                int f = IDX[t][b[q]];
                pred[1][f] |= e;
                if (!(nP >> f & 1)) { R |= e & nP; nP &= ~e; }
            }
        }
        nP = kill(nP, R);
        if (nP & CYC) rec(nP, assigned | 1u << s, nimg, nfree - 1);
        else nodes++;
        for (unsigned qs = assigned; qs; qs &= qs - 1) {
            int q = __builtin_ctz(qs);
            if (b[q] != t) pred[1][IDX[t][b[q]]] &= ~(1ull << IDX[s][q]);
        }
    }
}

static void tables(void) {
    /* cnt(i,f,j) = number of ways to give f free states values in [N] so that, with i values
       already used, exactly j values are used in all = C(N-i, j-i) * h(f, i, j-i),
       h(f,i,d) = sum_m (-1)^m C(d,m) (i+d-m)^f  (maps into i old + d new values hitting all d). */
    static long long C[N + 2][N + 2];
    for (int n = 0; n <= N; n++) {
        C[n][0] = 1;
        for (int k = 1; k <= n; k++) C[n][k] = C[n - 1][k - 1] + (k <= n - 1 ? C[n - 1][k] : 0);
    }
    for (int i = 0; i <= N; i++)
        for (int f = 0; f <= N; f++) {
            Weq[i][f] = Wgt[i][f] = 0;
            for (int j = i; j <= N && j - i <= f; j++) {
                int d = j - i;
                __int128 h = 0;
                for (int m = 0; m <= d; m++) {
                    __int128 pw = 1;
                    for (int x = 0; x < f; x++) pw *= (i + d - m);
                    h += (m & 1 ? -1 : 1) * (__int128)C[d][m] * pw;
                }
                uint64_t cnt = (uint64_t)((__int128)C[N - i][d] * h);
                if (j == K) Weq[i][f] += cnt;
                else if (j > K) Wgt[i][f] += cnt;
            }
        }
}

int main(int argc, char **argv) {
    int k = 0;
    for (int p = 0; p < N; p++)
        for (int q = p + 1; q < N; q++) { PA[k] = p; PB[k] = q; IDX[p][q] = IDX[q][p] = k++; }
    for (int e = 0; e < NP; e++) { ADJM[PA[e]] |= 1ull << e; ADJM[PB[e]] |= 1ull << e; }
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { perror(argv[1]); return 1; }
    int mod = argc > 3 ? atoi(argv[2]) : 1, rem = argc > 3 ? atoi(argv[3]) : 0;
    char line[256];
    static char done[1 << 16];                   /* classes already in an earlier output file */
    if (argc > 4) {
        FILE *dp = fopen(argv[4], "r");
        if (dp) {
            int r; unsigned long long x, y, z;
            while (fscanf(dp, "%d %llu %llu %llu", &r, &x, &y, &z) == 4) done[r] = 1;
            fclose(dp);
        }
    }
    for (int r = 0; fgets(line, sizeof line, fp); r++) {
        if (r % mod != rem || done[r]) continue;
        char *s = line;
        unsigned im = 0;
        for (int i = 0; i < N; i++) { a[i] = (int)strtol(s, &s, 10); im |= 1u << a[i]; }
        K = __builtin_popcount(im);
        tables();
        unsigned cyc = 0;
        for (int i = 0; i < N; i++) { int x = i; for (int j = 0; j < N; j++) x = a[x]; cyc |= 1u << x; }
        memset(pred, 0, sizeof pred);
        CYC = 0;
        uint64_t P = NP == 64 ? ~0ull : ((1ull << NP) - 1), R = 0;
        for (int e = 0; e < NP; e++) {
            int p = PA[e], q = PB[e];
            if ((cyc >> p & 1) && (cyc >> q & 1)) CYC |= 1ull << e;
            if (a[p] == a[q]) { sa[e] = -1; R |= 1ull << e; }
            else { sa[e] = IDX[a[p]][a[q]]; pred[0][sa[e]] |= 1ull << e; }
        }
        for (int e = 0; e < NP; e++) {
            ORB[e] = 0;
            if (!(CYC >> e & 1)) continue;
            int x = e;
            do { ORB[e] |= 1ull << x; x = sa[x]; } while (x != e);
        }
        P = kill(P & ~R, R);
        nodes = acc_eq = acc_gt = 0;
        if (P & CYC) rec(P, 0, 0, N);
        printf("%d %llu %llu %llu\n", r, (unsigned long long)acc_eq, (unsigned long long)acc_gt,
               (unsigned long long)nodes);
        fflush(stdout);
    }
    return 0;
}
