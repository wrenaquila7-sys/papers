/* fam.c: an independently written family checker (Proposition 9.2 and Appendix A.5 of the paper), written from the
 * statements of the pair rule (9.1). Notation: F is the table T of the paper, C is the coset bound C_T, G is Gamma_ij.
 *
 * Family = multiset of k's (k_l >= 1, sum <= 27, >= 2 parts).  Assignment = n_l in [1, F[k_l]] (a member with k >= 1 has a lattice
 * point, so n >= 1, and members with no lattice point contribute 0 and are dropped).
 * Pair constraint for members i, j (both orientations of the strict joint count, Theorem 8.4, and of the exceptional-pair
 * theorem, Theorem 8.6):
 *   G = max(delta(n_i), delta(n_j))                                        (strict joint count, both orientations)
 *   if n_j <= 29 and NOT (n_j in {14,15,16} and n_i <= C[k_i]):  G = 3       (exceptional pairs with Q = j, P = i, coset lemma)
 *   if n_i <= 29 and NOT (n_i in {14,15,16} and n_j <= C[k_j]):  G = 3       (exceptional pairs with Q = i, P = j)
 *   constraint: n_i + n_j <= 64 - G.
 * CS semantics (exact): max of sum n over assignments satisfying ALL pair constraints.  The family bound needs CSmax <= 64.
 * A semantics: max over ALL assignments of min(sum, min_pairs(64 - G + sum - n_i - n_j)) (a weaker sufficient form).
 * Modes: 0 = plain sums only, 1 = strict joint count only, 2 = full rule (the rule of the paper), 3 = full rule with an
 * alternative, stronger coset bound C3 (not used in the paper), 4 = a hypothetical stronger gain (not proved, not used).
 * Usage: fam F1 F2 ... F27 [verbose [mode]]   (the table, then verbose = 1 and mode = 2 by default). Prints per-family
 * results for CSmax >= 64 or Amax >= 64 (verbose 1) or one ALL line per family (verbose 2), then a summary.
 */
#include <stdio.h>
#include <stdlib.h>

static int F[28], C[28];
static int mode = 2;   /* 0: plain sums only, 1: strict joint count only, 2: strict joint count + exceptional pairs (full rule), 3: as 2 with the alternative coset bound C3, 4: hypothetical (see above) */
static int C3[28];
static int fq(int m) { if (m <= 0) return 0; for (int k = 1; k <= 27; k++) if (F[k] >= m) return k; return 1000; }
static void make_C(void) {
    for (int k = 0; k <= 27; k++) {
        int best = 0;
        for (int me = 0; me <= 16; me++) for (int m1 = 0; m1 <= 16; m1++) for (int m2 = 0; m2 <= 16; m2++) {
            int a = fq(me), b1 = fq(m1), b2 = fq(m2), b = b1 > b2 ? b1 : b2;
            if (a + b <= k && me + m1 + m2 > best) best = me + m1 + m2;
        }
        C[k] = best < 48 ? best : 48;
    }
    /* alternative, stronger coset bound C3 (not used in the paper): N_4(A) <= max_{u_e + u_o = N_3(A)} min(16, f(u_e)) + min(32, f(u_o)) */
    for (int k = 0; k <= 27; k++) {
        int best = 0;
        for (int ue = 0; ue <= k; ue++) { int uo = k - ue; int v = (F[ue] < 16 ? F[ue] : 16) + (F[uo] < 32 ? F[uo] : 32); if (v > best) best = v; }
        C3[k] = best < 48 ? best : 48;
    }
}
static int delta(int n) { int r = (16 - n % 16) % 16; return r < 3 ? r : 3; }   /* n >= 1: 16*ceil(n/16) - n, capped at 3 */
static int gainG(int ni, int ki, int nj, int kj) {
    if (mode == 0) return -1000;          /* no pair constraint at all */
    int G = delta(ni), d = delta(nj); if (d > G) G = d;
    if (mode == 1) return G;
    if (mode == 4) {   /* HYPOTHETICAL (NOT PROVED): gain 4 for 2 <= n_Q <= 29 unless the coset case (n_Q <= 16 and n_P <= C3[k_P]) */
        int g1 = delta(nj), g2 = delta(ni);
        if (nj >= 2 && nj <= 29 && !(nj <= 16 && ni <= C3[ki])) g1 = 4; else if (nj == 1) g1 = 3;
        if (ni >= 2 && ni <= 29 && !(ni <= 16 && nj <= C3[kj])) g2 = 4; else if (ni == 1) g2 = 3;
        if (nj <= 29 && !(nj >= 14 && nj <= 16 && ni <= C3[ki]) && g1 < 3) g1 = 3;   /* exceptional pairs as in Theorem 8.6, with C3 */
        if (ni <= 29 && !(ni >= 14 && ni <= 16 && nj <= C3[kj]) && g2 < 3) g2 = 3;
        return g1 > g2 ? g1 : g2;
    }
    if (nj <= 29 && !(nj >= 14 && nj <= 16 && ni <= C[ki])) G = 3;
    if (ni <= 29 && !(ni >= 14 && ni <= 16 && nj <= C[kj])) G = 3;
    return G;
}

#define MAXP 27
static int parts[MAXP], np;
static int n[MAXP];
static long long nfam = 0, nassign = 0;
static int CSmax, Amax, CSarg[MAXP], Aarg[MAXP];
static long long cnt_fail, cnt_eq64;     /* admissible assignments with sum > 64, == 64 (CS) */
static long long tot_fail_fam = 0, tot_bind_fam = 0, tot_Afail_fam = 0, tot_Abind_fam = 0;

static void eval_assign(void) {
    int s = 0; for (int i = 0; i < np; i++) s += n[i];
    int ok = 1, Ab = s;
    for (int i = 0; i < np; i++) for (int j = i + 1; j < np; j++) {
        int G = gainG(n[i], parts[i], n[j], parts[j]);
        if (n[i] + n[j] > 64 - G) ok = 0;
        int v = 64 - G + s - n[i] - n[j];
        if (v < Ab) Ab = v;
    }
    nassign++;
    if (ok) {
        if (s > CSmax) { CSmax = s; for (int i = 0; i < np; i++) CSarg[i] = n[i]; }
        if (s > 64) cnt_fail++;
        if (s == 64) cnt_eq64++;
    }
    if (Ab > Amax) { Amax = Ab; for (int i = 0; i < np; i++) Aarg[i] = n[i]; }
}
static void rec_assign(int l) {
    if (l == np) { eval_assign(); return; }
    for (int v = F[parts[l]]; v >= 1; v--) { n[l] = v; rec_assign(l + 1); }
}
static int verbose = 1;
static void do_family(void) {
    nfam++;
    CSmax = -1; Amax = -1; cnt_fail = 0; cnt_eq64 = 0;
    rec_assign(0);
    if (CSmax > 64) tot_fail_fam++;
    if (CSmax == 64) tot_bind_fam++;
    if (Amax > 64) tot_Afail_fam++;
    if (Amax == 64) tot_Abind_fam++;
    if (verbose == 2) { printf("ALL ("); for (int i = 0; i < np; i++) printf(i ? ",%d" : "%d", parts[i]); printf(") %d %d\n", CSmax, Amax); }
    else if (verbose && (CSmax >= 64 || Amax >= 64)) {
        printf("FAM (");
        for (int i = 0; i < np; i++) printf(i ? ",%d" : "%d", parts[i]);
        printf(") CSmax=%d at (", CSmax);
        for (int i = 0; i < np; i++) printf(i ? ",%d" : "%d", CSarg[i]);
        printf(") #adm>64=%lld #adm==64=%lld | Amax=%d at (", cnt_fail, cnt_eq64, Amax);
        for (int i = 0; i < np; i++) printf(i ? ",%d" : "%d", Aarg[i]);
        printf(")%s%s\n", CSmax > 64 ? " CS-FAIL" : (CSmax == 64 ? " CS-BIND" : ""), Amax > 64 ? " A-FAIL" : (Amax == 64 ? " A-BIND" : ""));
    }
}
static void rec_part(int s, int mx) {      /* parts in non-increasing order, s = remaining classes */
    if (np >= 2) do_family();
    for (int k = (s < mx ? s : mx); k >= 1; k--) { parts[np++] = k; rec_part(s - k, k); np--; }
}
int main(int argc, char **argv) {
    if (argc < 28) { fprintf(stderr, "need 27 table entries\n"); return 1; }
    F[0] = 0; for (int k = 1; k <= 27; k++) F[k] = atoi(argv[k]);
    if (argc > 28) verbose = atoi(argv[28]);
    if (argc > 29) mode = atoi(argv[29]);
    printf("MODE %d\n", mode);
    make_C();
    if (mode == 3) { for (int k = 0; k <= 27; k++) if (C3[k] > C[k]) { fprintf(stderr, "C3 > C at %d\n", k); return 2; } for (int k = 0; k <= 27; k++) C[k] = C3[k]; }
    printf("TABLE"); for (int k = 1; k <= 27; k++) printf(" %d", F[k]); printf("\n");
    printf("C_f(k) k=0..27:"); for (int k = 0; k <= 27; k++) printf(" %d", C[k]); printf("\n");
    np = 0; rec_part(27, 27);
    printf("SUMMARY families=%lld assignments=%lld CS_fail_families=%lld CS_binding_families=%lld A_fail_families=%lld A_binding_families=%lld\n",
           nfam, nassign, tot_fail_fam, tot_bind_fam, tot_Afail_fam, tot_Abind_fam);
    return 0;
}
