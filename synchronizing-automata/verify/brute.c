/* brute.c: check single lines of the output of count.c (then called ns6.c) the slow way.  For one class representative a
 * it tries every map b with |image b| >= |image a| and tests the pair (a,b) directly (a pair of
 * states is mergeable if a letter collapses it or sends it to a mergeable pair).  No search, no
 * tables, nothing shared with count.c except the input file.  About 10^10 maps for N = 10.
 *
 * Build: cc -O3 -DN=10 -o brute brute.c     Run: ./brute reps10.txt 4321  -> "4321 eq gt"
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#ifndef N
#define N 10
#endif
#define NP (N * (N - 1) / 2)
int main(int argc, char **argv) {
    int a[N], b[N] = {0}, Q[N][N], PI[NP], PJ[NP], k = 0;
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) { PI[k] = i; PJ[k] = j; Q[i][j] = Q[j][i] = k++; }
    for (int i = 0; i < N; i++) Q[i][i] = NP;
    FILE *fp = fopen(argv[1], "r"); int want = atoi(argv[2]); char line[256];
    for (int r = 0; fgets(line, sizeof line, fp); r++) if (r == want) { char *s = line; for (int i = 0; i < N; i++) a[i] = (int)strtol(s, &s, 10); }
    unsigned ima = 0; for (int i = 0; i < N; i++) ima |= 1u << a[i];
    int K = __builtin_popcount(ima);
    uint64_t predA[NP + 1] = {0};
    for (int p = 0; p < NP; p++) predA[Q[a[PI[p]]][a[PJ[p]]]] |= 1ull << p;
    const uint64_t full = (1ull << NP) - 1;
    uint64_t eq = 0, gt = 0;
    for (;;) {
        unsigned imb = 0; for (int i = 0; i < N; i++) imb |= 1u << b[i];
        int kb = __builtin_popcount(imb);
        if (kb >= K) {
            uint64_t predB[NP + 1]; memset(predB, 0, sizeof predB);
            for (int p = 0; p < NP; p++) predB[Q[b[PI[p]]][b[PJ[p]]]] |= 1ull << p;
            uint64_t M = predA[NP] | predB[NP], F = M;
            while (F && M != full) { int q = __builtin_ctzll(F); F &= F - 1; uint64_t nw = (predA[q] | predB[q]) & ~M; M |= nw; F |= nw; }
            if (M != full) { if (kb == K) eq++; else gt++; }
        }
        int i = 0; while (i < N && ++b[i] == N) b[i++] = 0;
        if (i == N) break;
    }
    printf("%d %llu %llu\n", want, (unsigned long long)eq, (unsigned long long)gt);
    return 0;
}
