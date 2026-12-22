/* colour.c: the second program for Proposition 9.1 of the note "Discrete monotonicity of residue counts: failure from
 * rank four, and the moduli 2 and 3 in rank three" (the first is classes.c).
 *
 * Proposition 9.1. Let C1, C2, C3 be subsets of F_3^3 such that
 *   (i)   c1 + c2 + c3 != 0 for all c1 in C1, c2 in C2, c3 in C3,
 *   (ii)  |Ci| <= 8 for i = 1, 2, 3,
 *   (iii) Ci contains at least |Ci| - 4 lines for i = 1, 2, 3,
 *   (iv)  at least 2|Ci| - 8 points of Ci lie on lines contained in Ci, for i = 1, 2, 3.
 * Then |C1 u C2 u C3| <= 18.
 *
 * Method. Each point p of F_3^3 = {0,1,2}^3 receives its list L(p) = {i : p in Ci}, coded by an option:
 * 0 = {}, 1 = {1}, 2 = {2}, 3 = {3}, 4 = {1,2}, 5 = {1,3}, 6 = {2,3}. Three elements of F_3^3 have sum 0 exactly when they
 * are equal or form a line, so (i) says that no list has three elements and that no line {p, q, r} admits distinct
 * a in L(p), b in L(q), c in L(r) (a "rainbow" line). The search is depth first and takes next an unassigned point with
 * the fewest nonempty options left. It maintains (i) by forward checking: when p receives a list, it removes from the
 * options of the third point of every line through p and an assigned point with nonempty list the options that would
 * make that line rainbow, and it re-tests every line whose three points are assigned. It refuses a list that would make
 * some |Ci| exceed CAP, and it abandons a branch as soon as the points with empty list, together with the unassigned
 * points that have no nonempty option left, are more than MAXU. So every complete assignment ("leaf") satisfies (i),
 * |Ci| <= CAP and |C1 u C2 u C3| >= 27 - MAXU. At each leaf the program tests (iii) and, if LIPLUS = 1, also (iv). "ok"
 * counts the leaves that pass. D denotes the number of points with a list of two elements.
 *
 * Normalisation (MODE). The hypotheses are invariant under the affine group of F_3^3 and under permutations of the three
 * sets. If (i), (ii) hold and the union has at least 19 points (MAXU <= 8), then |C1| + |C2| + |C3| >= 19 + D, so every
 * Ci has at least 3 points.
 *   MODE 0, normalisation (N1), the triples with D = 0: all lists have at most one element. Points a in C1, b in C2,
 *     c in C3 are distinct, and not collinear by (i). The affine group is transitive on ordered non-collinear triples,
 *     so we may take L(0,0,0) = {1}, L(1,0,0) = {2}, L(0,1,0) = {3}.
 *   MODE 1, normalisation (N2)+(N3), the triples with D >= 1: after renumbering the sets and a translation,
 *     L(0,0,0) = {1,2}. Then 3 is not in L(0,0,0) by (i), and a linear map moves a point of C3 to (1,0,0). At most two
 *     points of C3 lie on the line through 0 and (1,0,0), so C3 has a point off that line, and a linear map fixing
 *     (1,0,0) moves it to (0,1,0). So 3 lies in L(1,0,0) and in L(0,1,0).
 * The two modes together cover every triple. The same argument applies with MAXU = 9 (union at least 18), where every
 * Ci still has at least 2 points, and C3 at least 3 points when D >= 1.
 * Points are numbered x + 3y + 9z for (x,y,z) in {0,1,2}^3, so 1 = (1,0,0) and 3 = (0,1,0).
 *
 * Build: gcc -O2 -o colour colour.c        Usage: colour CAP MAXU PRINT LIPLUS MODE
 *   colour 8 8 0 1 0  and  colour 8 8 0 1 1      Proposition 9.1: both report ok 0.
 * Controls with weakened hypotheses (LIPLUS = 0: only (iii) is tested, and the leaves are the triples under (i), (ii)):
 *   colour 8 5 0 0 0  and  colour 8 5 0 0 1      leaves 0: under (i), (ii) no union has 22 or more points.
 *   colour 8 6 0 0 0  and  colour 8 6 0 0 1      leaves 1008 and 24: unions of 21 points occur under (i), (ii).
 *   colour 8 7 0 0 0  and  colour 8 7 0 0 1      ok 0: under (i), (ii), (iii) no union has 20 or more points.
 *   colour 8 8 0 0 0  and  colour 8 8 0 0 1      ok 7632 and 618: unions of 19 points occur under (i), (ii), (iii).
 *   colour 8 9 0 1 0  and  colour 8 9 0 1 1      ok 106740 and 134454 (leaves 492217470 and 149413062, about 20 and
 *                                               10 min of CPU): unions of 18 points occur under (i)-(iv).
 *   colour 6 9 0 1 0                            ok 576 (leaves 2231964, about a minute): the same with |Ci| <= 6.
 * PRINT = 1 prints every leaf that passes, as the 27 options. The program also prints, for the record, how many leaves
 * have each sorted triple of sizes |C1|, |C2|, |C3|. (The first output line starts with the program's working name, q9.)
 */
#include <stdio.h>
#include <stdlib.h>

static int third[27][27];
static int CAP, MAXU, PRINT, LIPLUS = 1, MODE = 0;
static long long nodes = 0, nsol = 0, nlines_ok = 0;
static int opt[27];              /* chosen option, -1 unassigned */
static const int MASK[7] = {0, 1, 2, 4, 3, 5, 6};  /* option -> colour bitmask (bit0=colour1, bit1=2, bit2=3) */
static int cnt[3];
static int zeros;
static int rtab[8][8];           /* rtab[a][b] = set of options o such that (a,b,MASK[o]) has an SDR onto {1,2,3} */
static int lines[117][3];
static long long profile_hist[10][10][10];

static int vx(int i, int k) { if (k == 0) return i % 3; if (k == 1) return (i / 3) % 3; return i / 9; }

static int sdr(int a, int b, int c) {
    static const int perm[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    for (int i = 0; i < 6; i++)
        if (((a >> perm[i][0]) & 1) && ((b >> perm[i][1]) & 1) && ((c >> perm[i][2]) & 1)) return 1;
    return 0;
}

static void leaf(void) {
    nsol++;
    int ok = 1, nl[3], sz[3];
    for (int t = 0; t < 3; t++) {
        sz[t] = cnt[t];
        nl[t] = 0;
        for (int l = 0; l < 117; l++) {
            int in = 1;
            for (int j = 0; j < 3; j++) if (!((MASK[opt[lines[l][j]]] >> t) & 1)) { in = 0; break; }
            nl[t] += in;
        }
        if (nl[t] < sz[t] - 4) ok = 0;
        if (LIPLUS) {
            int on[27] = {0}, np = 0;
            for (int l = 0; l < 117; l++) {
                int in = 1;
                for (int j = 0; j < 3; j++) if (!((MASK[opt[lines[l][j]]] >> t) & 1)) { in = 0; break; }
                if (in) on[lines[l][0]] = on[lines[l][1]] = on[lines[l][2]] = 1;
            }
            for (int p = 0; p < 27; p++) np += on[p];
            if (np < 2 * sz[t] - 8) ok = 0;
        }
    }
    if (ok) {
        nlines_ok++;
        if (PRINT) {
            printf("OK sizes %d %d %d lines %d %d %d U %d :", sz[0], sz[1], sz[2], nl[0], nl[1], nl[2], zeros);
            for (int p = 0; p < 27; p++) printf(" %d", opt[p]);
            printf("\n");
        }
    }
    /* histogram of (sizes) for the record, sorted */
    int s[3] = {sz[0], sz[1], sz[2]};
    for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++) if (s[j] < s[i]) { int x = s[i]; s[i] = s[j]; s[j] = x; }
    if (s[2] < 10) profile_hist[s[0]][s[1]][s[2]]++;
}

static void dfs(const unsigned char *dom) {
    nodes++;
    int best = -1, bestsz = 99, forced = 0, unass = 0;
    for (int p = 0; p < 27; p++) {
        if (opt[p] >= 0) continue;
        unass++;
        int d = dom[p] & 0x7E;  /* options 1..6 */
        int sz = __builtin_popcount(d);
        if (sz == 0) forced++;
        if (sz < bestsz) { bestsz = sz; best = p; }
    }
    if (unass == 0) { leaf(); return; }
    if (zeros + forced > MAXU) return;
    int p = best;
    unsigned char nd[27];
    static const int order[7] = {1, 2, 3, 4, 5, 6, 0};
    for (int oi = 0; oi < 7; oi++) {
        int o = order[oi];
        if (!((dom[p] >> o) & 1)) continue;
        if (o == 0) {
            if (zeros + 1 > MAXU) continue;
            opt[p] = 0; zeros++;
            dfs(dom);
            zeros--; opt[p] = -1;
            continue;
        }
        int m = MASK[o];
        int capok = 1;
        for (int t = 0; t < 3; t++) if (((m >> t) & 1) && cnt[t] >= CAP) capok = 0;
        if (!capok) continue;
        int ok = 1;
        for (int q = 0; q < 27; q++) nd[q] = dom[q];
        for (int q = 0; q < 27 && ok; q++) {
            if (opt[q] <= 0) continue;
            int r = third[p][q];
            if (opt[r] >= 0) { if (sdr(m, MASK[opt[q]], MASK[opt[r]])) ok = 0; }
            else nd[r] &= (unsigned char)~rtab[m][MASK[opt[q]]];
        }
        if (!ok) continue;
        opt[p] = o;
        for (int t = 0; t < 3; t++) if ((m >> t) & 1) cnt[t]++;
        dfs(nd);
        for (int t = 0; t < 3; t++) if ((m >> t) & 1) cnt[t]--;
        opt[p] = -1;
    }
}

int main(int argc, char **argv) {
    CAP = argc > 1 ? atoi(argv[1]) : 8;
    MAXU = argc > 2 ? atoi(argv[2]) : 6;
    PRINT = argc > 3 ? atoi(argv[3]) : 0;
    for (int p = 0; p < 27; p++)
        for (int q = 0; q < 27; q++) {
            if (p == q) { third[p][q] = -1; continue; }
            int r = 0, mm = 1;
            for (int k = 0; k < 3; k++) { int s = (6 - vx(p, k) - vx(q, k)) % 3; r += s * mm; mm *= 3; }
            third[p][q] = r;
        }
    int nl = 0;
    for (int p = 0; p < 27; p++) for (int q = p + 1; q < 27; q++) {
        int r = third[p][q];
        if (r > q) { lines[nl][0] = p; lines[nl][1] = q; lines[nl][2] = r; nl++; }
    }
    if (nl != 117) { printf("line count %d\n", nl); return 1; }
    for (int a = 0; a < 8; a++) for (int b = 0; b < 8; b++) {
        rtab[a][b] = 0;
        for (int o = 1; o < 7; o++) if (sdr(a, b, MASK[o])) rtab[a][b] |= (1 << o);
    }
    unsigned char dom[27];
    for (int p = 0; p < 27; p++) { opt[p] = -1; dom[p] = 0x7F; }
    /* normalisation by domain restriction */
    LIPLUS = argc > 4 ? atoi(argv[4]) : 1;
    MODE = argc > 5 ? atoi(argv[5]) : 0;
    if (MODE == 0) {          /* single colours only (D = 0), normalisation (N1): col(0)=1, col(e1)=2, col(e2)=3 */
        for (int p = 0; p < 27; p++) dom[p] = 0x0F;          /* options 0,1,2,3 = uncoloured, {1}, {2}, {3} */
        dom[0] = 1 << 1; dom[1] = 1 << 2; dom[3] = 1 << 3;
    } else {                  /* D >= 1, normalisation (N2)+(N3): L(0) = {1,2}, 3 in L(e1), 3 in L(e2) */
        dom[0] = 1 << 4;                                      /* option 4 = {1,2} */
        dom[1] = (1 << 3) | (1 << 5) | (1 << 6);
        dom[3] = (1 << 3) | (1 << 5) | (1 << 6);
    }
    cnt[0] = cnt[1] = cnt[2] = 0; zeros = 0;
    dfs(dom);
    printf("q9 MODE %d LIPLUS %d CAP %d MAXU %d leaves %lld ok %lld nodes %lld\n", MODE, LIPLUS, CAP, MAXU, nsol, nlines_ok, nodes);
    for (int a = 0; a < 10; a++) for (int b = a; b < 10; b++) for (int c = b; c < 10; c++)
        if (profile_hist[a][b][c]) printf("  sizes %d %d %d : %lld\n", a, b, c, profile_hist[a][b][c]);
    return 0;
}
