/* classcheck.c: the per-class numbers of the search program (count.c), recomputed the slow way.
 *
 * For each map a in a file of class representatives, run through ALL N^N maps b, test the
 * automaton (a, b) directly, and print in count.c's format
 *     index   eq   gt
 * where eq = #{b : |image b| = |image a|, (a,b) not synchronizing} and gt the same with
 * |image b| > |image a|.  Nothing is shared with the search: no pruning, no tables.
 *
 * Build: cc -O3 -DN=7 -o classcheck7 classcheck.c      Run: ./classcheck7 reps7.txt [mod rem]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

#ifndef N
#define N 6
#endif
#define NP (N * (N - 1) / 2)

static int IDX[N][N], PA[NP + 1], PB[NP + 1];

static inline int is_sync(const int *a, const int *b) {
    uint64_t pred[NP + 1], M = 0, all = NP == 64 ? ~0ull : ((1ull << NP) - 1);
    for (int e = 0; e < NP; e++) pred[e] = 0;
    for (int e = 0; e < NP; e++) {
        int p = PA[e], q = PB[e];
        if (a[p] == a[q] || b[p] == b[q]) M |= 1ull << e;
        else { pred[IDX[a[p]][a[q]]] |= 1ull << e; pred[IDX[b[p]][b[q]]] |= 1ull << e; }
    }
    for (uint64_t todo = M; todo;) {
        int e = __builtin_ctzll(todo);
        todo &= todo - 1;
        uint64_t k = pred[e] & ~M;
        M |= k; todo |= k;
    }
    return M == all;
}

int main(int argc, char **argv) {
    int k = 0;
    for (int p = 0; p < N; p++)
        for (int q = p + 1; q < N; q++) { PA[k] = p; PB[k] = q; IDX[p][q] = IDX[q][p] = k++; }
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { perror(argv[1]); return 1; }
    int mod = argc > 3 ? atoi(argv[2]) : 1, rem = argc > 3 ? atoi(argv[3]) : 0;
    char line[256];
    for (int r = 0; fgets(line, sizeof line, fp); r++) {
        if (r % mod != rem) continue;
        int a[N], b[N];
        char *s = line;
        unsigned im = 0;
        for (int i = 0; i < N; i++) { a[i] = (int)strtol(s, &s, 10); im |= 1u << a[i]; }
        int K = __builtin_popcount(im);
        unsigned long long eq = 0, gt = 0;
        for (int i = 0; i < N; i++) b[i] = 0;
        for (;;) {
            unsigned imb = 0;
            for (int i = 0; i < N; i++) imb |= 1u << b[i];
            int J = __builtin_popcount(imb);
            if (J >= K && !is_sync(a, b)) { if (J == K) eq++; else gt++; }
            int i = N - 1;
            for (; i >= 0; i--) { if (++b[i] < N) break; b[i] = 0; }
            if (i < 0) break;
        }
        printf("%d %llu %llu\n", r, eq, gt);
        fflush(stdout);
    }
    return 0;
}
