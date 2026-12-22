// search3.cpp : a third program for the search over parity rows (Section 6 of the paper), written separately,
// without the code of search/band.cpp and audit/audit.cpp.
// The option -max is not used for any statement of the paper. It starts from the value T - 1 and prints this value
// also when no surviving node was found.
//
// Labels: F_3^3 encoded as x+3y+9z (0..26).  Rows p and positions i: binary 3-vectors encoded 0..7.
// Row p, position i  <->  residue p + 2i mod 4.
//
// Symmetry reductions used (each with its two-line justification):
//  (a) masks O up to AGL(3,3): all conditions are invariant under affine relabelling of F_3^3 (midpoint label -x-y,
//      collinearity, planes, triple sums up to the linear part).  Orbit representatives = least mask of each orbit,
//      computed by applying all 303264 group elements (group enumerated by brute force, no generators).
//  (b) a largest row is moved to parity 0 by a binary translation of row indices (conditions depend on rows only via XOR).
//  (c) each row's positions may be translated independently (conditions use i^j, i^j^l (xor of three = translate), and
//      position offsets i^d), so every row has its first (least) label at position 0.
//  (d) first row only: the linear part L of AGL(3,2) acting on rows and positions simultaneously (row 0 fixed) normalises
//      the first row's positions: pos[1]=1, pos[2]=2, the first label with position outside {0,1,2,3} at 4.
//  NOT used by default: the "least version of the first row under Stab(O)" (option -stab, for comparing counts only).
#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u32;
typedef uint64_t u64;

static int CO[27][3];
static int ADDT[27][27], NEGT[27], NST[27][27], SUBT[27][27];
static inline int enc3(int a, int b, int c) {
  a = ((a % 3) + 3) % 3; b = ((b % 3) + 3) % 3; c = ((c % 3) + 3) % 3; return a + 3 * b + 9 * c;
}
static inline u32 bit(int x) { return 1u << x; }
static inline int pc(u32 m) { return __builtin_popcount(m); }

// mask maps: translation by a, negation
static u32 TRT[27][3][512], NEGM[3][512];
static inline u32 trmask(u32 M, int a) { return TRT[a][0][M & 511] | TRT[a][1][(M >> 9) & 511] | TRT[a][2][M >> 18]; }
static inline u32 negmask(u32 M) { return NEGM[0][M & 511] | NEGM[1][(M >> 9) & 511] | NEGM[2][M >> 18]; }
// {-a-u : u in M}
static inline u32 nsmask(u32 M, int a) { return trmask(negmask(M), NEGT[a]); }

static void init_tables() {
  for (int x = 0; x < 27; x++) { CO[x][0] = x % 3; CO[x][1] = (x / 3) % 3; CO[x][2] = x / 9; }
  for (int x = 0; x < 27; x++) {
    NEGT[x] = enc3(-CO[x][0], -CO[x][1], -CO[x][2]);
    for (int y = 0; y < 27; y++) {
      ADDT[x][y] = enc3(CO[x][0] + CO[y][0], CO[x][1] + CO[y][1], CO[x][2] + CO[y][2]);
      SUBT[x][y] = enc3(CO[x][0] - CO[y][0], CO[x][1] - CO[y][1], CO[x][2] - CO[y][2]);
      NST[x][y] = enc3(-CO[x][0] - CO[y][0], -CO[x][1] - CO[y][1], -CO[x][2] - CO[y][2]);
    }
  }
  for (int a = 0; a < 27; a++)
    for (int ch = 0; ch < 3; ch++)
      for (int v = 0; v < 512; v++) {
        u32 r = 0;
        for (int b = 0; b < 9; b++) if (v >> b & 1) r |= bit(ADDT[ch * 9 + b][a]);
        TRT[a][ch][v] = r;
      }
  for (int ch = 0; ch < 3; ch++)
    for (int v = 0; v < 512; v++) {
      u32 r = 0;
      for (int b = 0; b < 9; b++) if (v >> b & 1) r |= bit(NEGT[ch * 9 + b]);
      NEGM[ch][v] = r;
    }
  // self-test of the tables against slow loops
  for (int t = 0; t < 2000; t++) {
    u32 M = (u32)((((u64)rand() << 16) ^ rand()) & ((1u << 27) - 1));
    int a = rand() % 27;
    u32 r1 = 0, r2 = 0;
    for (int u = 0; u < 27; u++) if (M >> u & 1) { r1 |= bit(NST[a][u]); r2 |= bit(ADDT[u][a]); }
    if (r1 != nsmask(M, a) || r2 != trmask(M, a)) { fprintf(stderr, "table self-test failed\n"); exit(2); }
  }
}

// ---------------- AGL(3,3) by brute force ----------------
static vector<array<uint8_t, 27>> GRP;
static void build_group() {
  int cntGL = 0;
  for (int e = 0; e < 19683; e++) {
    int m[9], t = e;
    for (int i = 0; i < 9; i++) { m[i] = t % 3; t /= 3; }
    int det = m[0] * (m[4] * m[8] - m[5] * m[7]) - m[1] * (m[3] * m[8] - m[5] * m[6]) + m[2] * (m[3] * m[7] - m[4] * m[6]);
    det = ((det % 3) + 3) % 3;
    if (!det) continue;
    cntGL++;
    for (int c = 0; c < 27; c++) {
      array<uint8_t, 27> p;
      u32 seen = 0;
      for (int x = 0; x < 27; x++) {
        int y0 = m[0] * CO[x][0] + m[1] * CO[x][1] + m[2] * CO[x][2] + CO[c][0];
        int y1 = m[3] * CO[x][0] + m[4] * CO[x][1] + m[5] * CO[x][2] + CO[c][1];
        int y2 = m[6] * CO[x][0] + m[7] * CO[x][1] + m[8] * CO[x][2] + CO[c][2];
        p[x] = (uint8_t)enc3(y0, y1, y2);
        seen |= bit(p[x]);
      }
      if (seen != (1u << 27) - 1) { fprintf(stderr, "not a bijection\n"); exit(2); }
      GRP.push_back(p);
    }
  }
  if (cntGL != 11232 || GRP.size() != 303264) { fprintf(stderr, "group order wrong %d %zu\n", cntGL, GRP.size()); exit(2); }
  // distinctness of the 303264 permutations
  set<string> s;
  for (auto& p : GRP) s.insert(string((const char*)p.data(), 27));
  if (s.size() != 303264) { fprintf(stderr, "group elements not distinct\n"); exit(2); }
}
static inline u32 applyp(const array<uint8_t, 27>& p, u32 m) {
  u32 r = 0;
  while (m) { int x = __builtin_ctz(m); m &= m - 1; r |= bit(p[x]); }
  return r;
}
static long long binom(int n, int k) {
  long long r = 1;
  for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
  return r;
}
struct OrbitInfo { u32 rep; long long size, stab; };
static vector<OrbitInfo> orbit_reps(int k) {
  vector<u64> vis((1ull << 27) / 64, 0);
  vector<OrbitInfo> out;
  u32 m = (1u << k) - 1, lim = 1u << 27;
  long long total = 0, nm = 0;
  while (m < lim) {
    nm++;
    if (!(vis[m >> 6] >> (m & 63) & 1)) {
      long long cnt = 0, st = 0;
      for (auto& g : GRP) {
        u32 im = applyp(g, m);
        if (pc(im) != k) { fprintf(stderr, "image size\n"); exit(2); }
        if (im == m) st++;
        if (!(vis[im >> 6] >> (im & 63) & 1)) { vis[im >> 6] |= 1ull << (im & 63); cnt++; }
      }
      if (cnt * st != 303264) { fprintf(stderr, "orbit-stabiliser fails\n"); exit(2); }
      out.push_back({m, cnt, st});
      total += cnt;
    }
    u32 c = m & (0u - m), r = m + c;
    m = (((r ^ m) >> 2) / c) | r;
  }
  if (total != binom(27, k) || nm != binom(27, k)) { fprintf(stderr, "orbit sizes do not sum to C(27,k)\n"); exit(2); }
  return out;
}

// ---------------- per-mask data ----------------
static int K, B, T, NEED;
static u32 O;
static u32 G[27];
static int NRM[13];
static u32 PL[13][3], SUM3[13][3];
static bool off[400];    // off[n]: part n of the conditions switched off (see README). 1 = forced sets at d != 0 not used,
                         // 2 = (R2), 3 = plane test, 31 = its h>=7 part, 32 = its h=6 part, 33 = its five-position part,
                         // 4 = (P1)-(P3), 41 = (P3) only, 5 = (P5), 6 = (P4), 61 = the forcing in (P4) (cover check kept)
static bool countAll = false, noJI = false, i3new = false;  // count nodes before the excess pruning (pruning-order variant)
static bool useStab = false, stopFirst = false, verbose = false;
static vector<array<uint8_t, 27>> STAB;

static void mask_setup(u32 mask) {
  O = mask; K = pc(mask);
  for (int x = 0; x < 27; x++) {
    u32 g = 0;
    for (int y = 0; y < 27; y++) if ((O >> y & 1) && (O >> NST[x][y] & 1)) g |= bit(y);
    G[x] = g;
  }
  int nn = 0;
  for (int n = 1; n < 27; n++) {
    int f = CO[n][0] ? CO[n][0] : (CO[n][1] ? CO[n][1] : CO[n][2]);
    if (f != 1) continue;
    NRM[nn] = n;
    for (int c = 0; c < 3; c++) { PL[nn][c] = 0; SUM3[nn][c] = 0; }
    for (int x = 0; x < 27; x++) {
      int v = (CO[n][0] * CO[x][0] + CO[n][1] * CO[x][1] + CO[n][2] * CO[x][2]) % 3;
      PL[nn][v] |= bit(x);
    }
    for (int c = 0; c < 3; c++) {
      vector<int> e;
      for (int x = 0; x < 27; x++) if ((PL[nn][c] & O) >> x & 1) e.push_back(x);
      for (size_t a = 0; a < e.size(); a++)
        for (size_t b2 = a + 1; b2 < e.size(); b2++)
          for (size_t c2 = b2 + 1; c2 < e.size(); c2++) SUM3[nn][c] |= bit(ADDT[ADDT[e[a]][e[b2]]][e[c2]]);
    }
    nn++;
  }
  if (nn != 13) { fprintf(stderr, "normals\n"); exit(2); }
}

struct Opt {
  u32 F[8];
  u32 S;
  int8_t lab[8];   // label at position i, -1 if unoccupied
  uint8_t occ, h, norm1;
};
static vector<Opt> OPTS;
struct GroupS { u32 S; int beg, end, h; };
static vector<GroupS> GROUPS;
static bool maxMode = false;
static int NEEDCUR, BEST, MAXSTART = -1000, HF = 0;
static string BESTCONF;

// ---------------- state and propagation ----------------
struct State {
  u32 U[8], Req[8];
  u32 Yb[8][8];
  int nch;
  int chP[8], chO[8];
  int chosen;  // bitmask of parities with a placed row
};
static long long nProp = 0;

static inline void addReq(State& s, int r, u32 M) {
  u32 nw = M & ~s.Req[r];
  s.Req[r] |= M;
  while (nw) { int x = __builtin_ctz(nw); nw &= nw - 1; s.U[r] &= G[x]; }
}
static void place(State& s, int q, int oi) {
  const Opt& o = OPTS[oi];
  s.chP[s.nch] = q; s.chO[s.nch] = oi; s.nch++; s.chosen |= 1 << q;
  if (off[1]) addReq(s, q, o.F[0]);
  else for (int d = 0; d < 8; d++) addReq(s, q ^ d, o.F[d]);
  for (int i = 0; i < 8; i++) s.Yb[q][i] = (o.occ >> i & 1) ? O : 0;
}
static int planeOf(u32 U) {  // returns 3*normalIndex + c if U is contained in a plane, else -1
  for (int n = 0; n < 13; n++)
    for (int c = 0; c < 3; c++)
      if ((U & ~PL[n][c]) == 0) return 3 * n + c;
  return -1;
}
static bool fiveRowOK(u32 U, const Opt& o) {
  int pl = planeOf(U);
  int n = pl / 3, c = pl % 3;
  int l[8], h = 0;
  for (int x = 0; x < 27; x++) if (o.S >> x & 1) l[h++] = x;
  int nl = 0, v = -1, mv = -1;
  for (int a = 0; a < h; a++)
    for (int b2 = a + 1; b2 < h; b2++)
      for (int c2 = b2 + 1; c2 < h; c2++)
        if (ADDT[ADDT[l[a]][l[b2]]][l[c2]] == 0) { nl++; v = SUBT[l[b2]][l[a]]; mv = SUBT[l[a]][l[b2]]; }
  if (nl != 1) return off[331] ? true : false;   // 331: the "exactly one full line" part switched off
  if (off[332]) return true;                         // 332: the outside-plane triples part switched off
  int c1 = (c + 1) % 3, c2 = (c + 2) % 3;
  bool ok = ((SUM3[n][c1] >> v & 1) && (SUM3[n][c2] >> mv & 1)) || ((SUM3[n][c1] >> mv & 1) && (SUM3[n][c2] >> v & 1));
  return ok;
}
static bool propagate(State& s) {
  nProp++;
  for (int iter = 0; iter < 1000; iter++) {
    State old = s;
    for (int q = 0; q < 8; q++) if (s.Req[q] & ~s.U[q]) return false;
    for (int c = 0; c < s.nch; c++) {
      int p = s.chP[c];
      const Opt& o = OPTS[s.chO[c]];
      u32 uni = 0;
      for (int i = 0; i < 8; i++) {
        if (!(o.occ >> i & 1)) continue;
        u32 y = s.Yb[p][i] & s.U[p];
        if (!off[4])
          for (int j = 0; j < 8; j++)
            if ((o.occ >> j & 1) && !(noJI && j == i)) y &= nsmask(s.U[p ^ i ^ j], o.lab[j]);
        s.Yb[p][i] = y;
        if (!(y >> o.lab[i] & 1)) return false;
        uni |= y;
      }
      if (!off[4]) s.U[p] &= uni;
      if (s.Req[p] & ~s.U[p]) return false;
      if (o.S & ~s.U[p]) return false;
      if (!off[4] && !off[41] && pc(s.U[p]) == o.h)
        for (int i = 0; i < 8; i++) if (o.occ >> i & 1) s.Yb[p][i] = bit(o.lab[i]);
      if (!off[3] && o.h >= 5 && (!i3new || c == s.nch - 1)) {
        int pl = planeOf(s.U[p]);
        if (pl >= 0) {
          if (o.h >= 7 && !off[31]) return false;
          if (o.h == 6 && K <= 22 && !off[32]) return false;
          if (o.h == 5 && !off[33] && !fiveRowOK(s.U[p], o)) return false;
        }
      }
    }
    if (!off[5]) {
      for (int a = 0; a < s.nch; a++)
        for (int b2 = a + 1; b2 < s.nch; b2++) {
          int pa = s.chP[a], pb = s.chP[b2];
          const Opt& oa = OPTS[s.chO[a]];
          const Opt& ob = OPTS[s.chO[b2]];
          u32 com = oa.S & ob.S;
          int d = pa ^ pb;
          while (com) {
            int x = __builtin_ctz(com); com &= com - 1;
            int i = -1, j = -1;
            for (int t = 0; t < 8; t++) { if (oa.lab[t] == x) i = t; if (ob.lab[t] == x) j = t; }
            u32 A1 = trmask(negmask(s.Yb[pa][i ^ d]), x);   // {x - z}
            u32 B1 = trmask(s.Yb[pb][j ^ d], NEGT[x]);       // {z - x}
            if (((A1 & B1) & ~bit(0)) == 0) return false;
          }
        }
    }
    if (!off[6]) {
      u32 cs = 0;
      for (int c = 0; c < s.nch; c++) cs |= OPTS[s.chO[c]].S;
      u32 cover = cs;
      for (int q = 0; q < 8; q++) if (!(s.chosen >> q & 1)) cover |= s.U[q];
      if (cover != O) return false;
      u32 nd = O & ~cs;
      while (nd) {
        int x = __builtin_ctz(nd); nd &= nd - 1;
        int cnt = 0, qq = -1;
        for (int q = 0; q < 8; q++) if (!(s.chosen >> q & 1) && (s.U[q] >> x & 1)) { cnt++; qq = q; }
        if (cnt == 0) return false;
        if (cnt == 1 && !off[61]) addReq(s, qq, bit(x));
      }
    }
    if (memcmp(&old, &s, sizeof(State)) == 0) return true;
  }
  fprintf(stderr, "propagation did not stabilise\n");
  exit(3);
}
static void init_state(State& s) {
  for (int q = 0; q < 8; q++) { s.U[q] = O; s.Req[q] = 0; for (int i = 0; i < 8; i++) s.Yb[q][i] = 0; }
  s.nch = 0; s.chosen = 0;
  for (int c = 0; c < 8; c++) { s.chP[c] = -1; s.chO[c] = -1; }
}

// ---------------- options ----------------
static long long nPlacements = 0, nItem2Rej = 0, nPreRej = 0;
static void build_options(int hmin) {
  OPTS.clear();
  vector<int> el;
  for (int x = 0; x < 27; x++) if (O >> x & 1) el.push_back(x);
  int n = el.size();
  vector<int> cur;
  // all pairwise-compatible subsets (labels increasing), sizes hmin..8, explicit pair test
  function<void(int)> rec = [&](int start) {
    int h = cur.size();
    if (h >= hmin) {
      // enumerate placements: pos[0] = 0, others distinct
      int l[8], pos[8];
      for (int m = 0; m < h; m++) l[m] = cur[m];
      u32 F[8], P[8];
      for (int d = 0; d < 8; d++) { F[d] = 0; P[d] = O; }
      F[0] = bit(l[0]); P[0] = G[l[0]];
      pos[0] = 0;
      int used = 1;
      function<void(int)> pr = [&](int m) {
        if (m == h) {
          nPlacements++;
          Opt o;
          for (int d = 0; d < 8; d++) o.F[d] = F[d];
          o.S = 0; o.occ = 0; o.h = h;
          for (int i = 0; i < 8; i++) o.lab[i] = -1;
          for (int a = 0; a < h; a++) { o.S |= bit(l[a]); o.occ |= 1 << pos[a]; o.lab[pos[a]] = l[a]; }
          // (R2): collinear triple of labels => the xor of their positions is occupied
          if (!off[2]) {
            for (int a = 0; a < h; a++)
              for (int b2 = a + 1; b2 < h; b2++)
                for (int c2 = b2 + 1; c2 < h; c2++)
                  if (ADDT[ADDT[l[a]][l[b2]]][l[c2]] == 0 && !(o.occ >> (pos[a] ^ pos[b2] ^ pos[c2]) & 1)) { nItem2Rej++; return; }
          }
          // first-row normalisation flag
          bool nm = (pos[0] == 0) && (h < 2 || pos[1] == 1) && (h < 3 || pos[2] == 2);
          if (nm) for (int a = 3; a < h; a++) if (pos[a] >= 4) { nm = (pos[a] == 4); break; }
          o.norm1 = nm;
          // single-row precheck (valid by monotonicity and invariance under translation of row indices)
          OPTS.push_back(o);
          State s; init_state(s); place(s, 0, (int)OPTS.size() - 1);
          if (!propagate(s)) { OPTS.pop_back(); nPreRej++; }
          return;
        }
        for (int ps = 1; ps < 8; ps++) {
          if (used >> ps & 1) continue;
          u32 sF[8], sP[8];
          memcpy(sF, F, sizeof F); memcpy(sP, P, sizeof P);
          bool ok = true;
          // the new label with itself (d = 0)
          if (!(P[0] >> l[m] & 1)) ok = false;
          else { F[0] |= bit(l[m]); P[0] &= G[l[m]]; }
          for (int j = 0; ok && j < m; j++) {
            int z = NST[l[m]][l[j]];
            int d = ps ^ pos[j];
            if (off[1] && d != 0) continue;
            if (F[d] >> z & 1) continue;
            if (!(P[d] >> z & 1)) { ok = false; break; }
            F[d] |= bit(z); P[d] &= G[z];
          }
          if (ok) { pos[m] = ps; used |= 1 << ps; pr(m + 1); used &= ~(1 << ps); }
          memcpy(F, sF, sizeof F); memcpy(P, sP, sizeof P);
        }
      };
      pr(1);
    }
    if (h == 8) return;
    for (int t = start; t < n; t++) {
      int y = el[t];
      bool ok = true;
      for (int x : cur) if (!(O >> NST[x][y] & 1)) { ok = false; break; }
      if (!ok) continue;
      cur.push_back(y);
      rec(t + 1);
      cur.pop_back();
    }
  };
  rec(0);
  GROUPS.clear();
  for (int i = 0; i < (int)OPTS.size();) {
    int j = i;
    while (j < (int)OPTS.size() && OPTS[j].S == OPTS[i].S) j++;
    GROUPS.push_back({OPTS[i].S, i, j, OPTS[i].h});
    i = j;
  }
  stable_sort(GROUPS.begin(), GROUPS.end(), [](const GroupS& a, const GroupS& b) { return a.h > b.h; });
}

// canonical test of a first-row option under Stab(O) (option -stab, needs h >= 5)
static bool isCanonical(const Opt& o) {
  int h = o.h;
  vector<int> pos0;  // positions in increasing label order
  for (int x = 0; x < 27; x++) if (o.S >> x & 1) for (int i = 0; i < 8; i++) if (o.lab[i] == x) pos0.push_back(i);
  for (auto& g : STAB) {
    vector<pair<int, int>> lp;
    u32 gS = 0;
    for (int i = 0; i < 8; i++) if (o.lab[i] >= 0) { int y = g[o.lab[i]]; lp.push_back({y, i}); gS |= bit(y); }
    sort(lp.begin(), lp.end());
    int q[8];
    for (int m = 0; m < h; m++) q[m] = lp[m].second ^ lp[0].second;
    int a1 = q[1], a2 = q[2], a3 = -1;
    for (int m = 3; m < h; m++) { int qm = q[m]; if (qm != 0 && qm != a1 && qm != a2 && qm != (a1 ^ a2)) { a3 = qm; break; } }
    if (a3 < 0) { fprintf(stderr, "canonical test needs a non-coplanar row\n"); exit(2); }
    int inv[8];
    for (int v = 0; v < 8; v++) { int im = ((v & 1) ? a1 : 0) ^ ((v & 2) ? a2 : 0) ^ ((v & 4) ? a3 : 0); inv[im] = v; }
    vector<int> np(h);
    for (int m = 0; m < h; m++) np[m] = inv[q[m]];
    if (gS < o.S) return false;
    if (gS == o.S && np < pos0) return false;
  }
  return true;
}

// ---------------- search ----------------
static long long CNT[10], SURV;
static vector<string> survivors;
static string describe(const State& s) {
  string r;
  char buf[256];
  for (int c = 0; c < s.nch; c++) {
    const Opt& o = OPTS[s.chO[c]];
    snprintf(buf, sizeof buf, "[p%d h%d:", s.chP[c], o.h);
    r += buf;
    for (int i = 0; i < 8; i++) if (o.lab[i] >= 0) { snprintf(buf, sizeof buf, " %d@%d", o.lab[i], i); r += buf; }
    r += "]";
  }
  return r;
}
struct Found {};
static inline bool fits(const Opt& o, int q, const State& s) {
  for (int d = 0; d < 8; d++) if (o.F[d] & ~s.U[q ^ d]) return false;
  return true;
}
static void dfs(const State& st, int last, int excess, int depth, vector<vector<int>>& lists) {
  int mx[9] = {0};
  for (int q = last + 1; q < 8; q++)
    for (int oi : lists[q]) mx[q] = max(mx[q], (int)OPTS[oi].h - B);
  int suf[9]; suf[8] = 0;
  for (int q = 7; q >= 0; q--) suf[q] = suf[q + 1] + (q > last ? mx[q] : 0);
  if (excess + suf[last + 1] < NEEDCUR) return;
  for (int q = last + 1; q < 8; q++) {
    if (excess + suf[q] < NEEDCUR) break;
    for (int oi : lists[q]) {
      const Opt& o = OPTS[oi];
      int e2 = excess + o.h - B;
      if (!countAll && e2 + suf[q + 1] < NEEDCUR) continue;
      if (!fits(o, q, st)) continue;
      State s2 = st;
      place(s2, q, oi);
      if (!propagate(s2)) continue;
      CNT[depth + 1]++;
      if (countAll && e2 + suf[q + 1] < NEEDCUR) continue;
      if (maxMode) {
        int tt = min(8 * B + e2, 8 * HF);
        if (tt > BEST) { BEST = tt; BESTCONF = describe(s2); NEEDCUR = BEST + 1 - 8 * B; }
        if (8 * HF < BEST + 1) return;
      } else if (e2 >= NEEDCUR) {
        SURV++;
        if (survivors.size() < 20) survivors.push_back(describe(s2));
        if (stopFirst) throw Found();
        continue;
      }
      {
        // phase 1: upper bound of the excess still available (lists are in h-descending order)
        int avail = 0;
        for (int q2 = q + 1; q2 < 8; q2++)
          for (int oj : lists[q2]) if (fits(OPTS[oj], q2, s2)) { avail += max(0, (int)OPTS[oj].h - B); break; }
        if (e2 + avail < NEEDCUR) continue;
      }
      vector<vector<int>> nl(8);
      for (int q2 = q + 1; q2 < 8; q2++)
        for (int oj : lists[q2]) if (fits(OPTS[oj], q2, s2)) nl[q2].push_back(oj);
      dfs(s2, q, e2, depth + 1, nl);
    }
  }
}
// returns true if the search exhausted (no surviving prefix)
static double tBuild = 0, tSearch = 0;
static bool search_mask(u32 mask, long long* cnt, long long& surv) {
  mask_setup(mask);
  clock_t c0 = clock();
  build_options(B + 1);
  clock_t c1 = clock();
  tBuild = (double)(c1 - c0) / CLOCKS_PER_SEC;
  if (verbose) { fprintf(stderr, "  [mask %u built %zu options in %zu groups, placements %lld, %.1fs]\n", mask, OPTS.size(), GROUPS.size(), nPlacements, tBuild); }
  for (int d = 0; d < 10; d++) CNT[d] = 0;
  SURV = 0;
  survivors.clear();
  NEEDCUR = NEED;
  if (maxMode) { BEST = max(T - 1, MAXSTART); BESTCONF = ""; NEEDCUR = BEST + 1 - 8 * B; }
  if (!maxMode && NEED <= 0) { surv = 1; tSearch = 0; return false; }
  try {
    for (size_t oi = 0; oi < OPTS.size(); oi++) {
      const Opt& o = OPTS[oi];
      int hfirstmin = max(B + 1, (8 * B + NEEDCUR + 7) / 8);
      if (!o.norm1 || o.h < hfirstmin) continue;
      HF = o.h;
      if (useStab && !isCanonical(o)) continue;
      State s; init_state(s); place(s, 0, (int)oi);
      if (!propagate(s)) continue;
      CNT[1]++;
      int e = o.h - B;
      if (maxMode) {
        int tt = min(8 * B + e, 8 * HF);
        if (tt > BEST) { BEST = tt; BESTCONF = describe(s); NEEDCUR = BEST + 1 - 8 * B; }
        if (8 * HF < BEST + 1) continue;
      } else if (e >= NEEDCUR) {
        SURV++; if (survivors.size() < 20) survivors.push_back(describe(s)); if (stopFirst) throw Found(); continue;
      }
      vector<vector<int>> lists(8);
      for (int q = 1; q < 8; q++)
        for (auto& g : GROUPS) {
          if (g.h > o.h || (g.S & ~s.U[q])) continue;
          for (int oj = g.beg; oj < g.end; oj++)
            if (fits(OPTS[oj], q, s)) lists[q].push_back(oj);
        }
      if (verbose && (CNT[1] % 500 == 0)) {
        size_t tl = 0; for (int q = 1; q < 8; q++) tl += lists[q].size();
        fprintf(stderr, "    first rows accepted %lld (option %zu of %zu) lists %zu cnt2 %lld cnt3 %lld t=%.1fs\n", CNT[1], oi, OPTS.size(), tl, CNT[2], CNT[3], (double)(clock() - c1) / CLOCKS_PER_SEC);
      }
      dfs(s, 0, e, 1, lists);
    }
  } catch (Found&) {}
  tSearch = (double)(clock() - c1) / CLOCKS_PER_SEC;
  for (int d = 0; d < 10; d++) cnt[d] += CNT[d];
  surv += SURV;
  return SURV == 0;
}


static int replay(const char* fn, u32 mask) {
  mask_setup(mask);
  OPTS.clear();
  int lab[8][8];
  for (int p = 0; p < 8; p++) for (int i = 0; i < 8; i++) lab[p][i] = -1;
  FILE* f = fopen(fn, "r");
  if (!f) { fprintf(stderr, "cannot open %s\n", fn); return 2; }
  int p, i, l;
  while (fscanf(f, "%d %d %d", &p, &i, &l) == 3) lab[p][i] = l;
  fclose(f);
  int hrow[8], best = -1;
  for (int q = 0; q < 8; q++) { hrow[q] = 0; for (int t = 0; t < 8; t++) if (lab[q][t] >= 0) hrow[q]++; if (best < 0 || hrow[q] > hrow[best]) best = q; }
  printf("REPLAY rows:"); for (int q = 0; q < 8; q++) printf(" %d", hrow[q]); printf("  largest at parity %d, moved to 0\n", best);
  vector<int> order;
  order.push_back(best);
  for (int q2 = 1; q2 < 8; q2++) { int q = q2 ^ best; if (hrow[q] > B) order.push_back(q); }
  // build Opt for each chosen row (positions as in the set)
  State s; init_state(s);
  int excess = 0;
  for (size_t c = 0; c < order.size(); c++) {
    int q = order[c];
    Opt o; o.S = 0; o.occ = 0; o.h = hrow[q]; o.norm1 = 0;
    for (int t = 0; t < 8; t++) { o.lab[t] = lab[q][t]; o.F[t] = 0; if (lab[q][t] >= 0) { o.S |= bit(lab[q][t]); o.occ |= 1 << t; } }
    if (pc(o.S) != o.h) { printf("  row %d: labels not distinct\n", q); return 1; }
    for (int a = 0; a < 8; a++) for (int b2 = 0; b2 < 8; b2++)
      if (lab[q][a] >= 0 && lab[q][b2] >= 0) {
        if (off[1] && (a ^ b2)) continue;
        o.F[a ^ b2] |= bit(NST[lab[q][a]][lab[q][b2]]);
      }
    bool ok1 = true;
    for (int d = 0; d < 8; d++) { u32 Fd = o.F[d]; u32 P = O; for (int z = 0; z < 27; z++) if (Fd >> z & 1) P &= G[z]; if (Fd & ~P) ok1 = false; }
    bool ok2 = true;
    for (int a = 0; a < 8; a++) for (int b2 = a + 1; b2 < 8; b2++) for (int c2 = b2 + 1; c2 < 8; c2++)
      if (lab[q][a] >= 0 && lab[q][b2] >= 0 && lab[q][c2] >= 0 && ADDT[ADDT[lab[q][a]][lab[q][b2]]][lab[q][c2]] == 0 && !(o.occ >> (a ^ b2 ^ c2) & 1)) ok2 = false;
    OPTS.push_back(o);
    State one; init_state(one); place(one, 0, (int)OPTS.size() - 1);
    bool pre = propagate(one);
    place(s, q ^ best, (int)OPTS.size() - 1);
    bool okp = propagate(s);
    excess += o.h - B;
    printf("  insert row (orig parity %d -> %d, h=%d): item1-forced-consistent=%d item2=%d single-row-precheck=%d propagate=%d excess=%d\n",
           q, q ^ best, o.h, ok1, ok2, pre, okp, excess);
    if (!ok1 || !ok2 || !pre || !okp) { printf("REPLAY FAIL\n"); return 1; }
  }
  printf("REPLAY PASS (excess %d, need %d with t=%d b=%d)\n", excess, NEED, T, B);
  return 0;
}

static int defaultB(int k) {
  static const int bb[] = {4, 4, 4, 4, 5, 5, 5, 6, 6};
  if (k == 14) return 4;
  if (k >= 15 && k <= 23) return bb[k - 15];
  return -1;
}

int main(int argc, char** argv) {
  srand(12345);
  init_tables();
  int k0 = -1, k1 = -1, Bov = -1, Tov = -1;
  const char* replayFile = nullptr;
  long long maskArg = -1;
  for (int a = 1; a < argc; a++) {
    string s = argv[a];
    if (s == "-k" && a + 2 < argc) { k0 = atoi(argv[++a]); k1 = atoi(argv[++a]); }
    else if (s == "-b") Bov = atoi(argv[++a]);
    else if (s == "-t") Tov = atoi(argv[++a]);
    else if (s == "-mask") maskArg = atoll(argv[++a]);
    else if (s == "-off") off[atoi(argv[++a])] = true;
    else if (s == "-stab") useStab = true;
    else if (s == "-first") stopFirst = true;
    else if (s == "-v") verbose = true;
    else if (s == "-max") maxMode = true;
    else if (s == "-countall") countAll = true;
    else if (s == "-noji") noJI = true;
    else if (s == "-i3new") i3new = true;
    else if (s == "-replay") replayFile = argv[++a];
    else { fprintf(stderr, "unknown arg %s\n", s.c_str()); return 1; }
  }
  build_group();
  printf("group AGL(3,3): %zu elements, distinct bijections, |GL(3,3)| = 11232 checked\n", GRP.size());
  printf("flags: stab=%d first=%d off=", useStab, stopFirst);
  for (int n = 1; n < 400; n++) if (off[n]) printf("%d,", n);
  printf(" countall=%d", countAll);
  printf("\n");
  fflush(stdout);
  if (maskArg >= 0) {
    u32 mask = (u32)maskArg;
    int k = pc(mask);
    B = (Bov >= 0) ? Bov : defaultB(k);
    T = (Tov >= 0) ? Tov : (64 * k) / 27 + 1;
    NEED = T - 8 * B;
    if (replayFile) return replay(replayFile, mask);
    if (useStab) {
      STAB.clear();
      for (auto& g : GRP) if (applyp(g, mask) == mask) STAB.push_back(g);
    }
    long long cnt[10] = {0}, surv = 0;
    clock_t c0 = clock();
    bool ex = search_mask(mask, cnt, surv);
    printf("MASK %u k=%d b=%d t=%d need=%d options=%zu placements=%lld item2rej=%lld prerej=%lld : %s surv=%lld counts",
           mask, k, B, T, NEED, OPTS.size(), nPlacements, nItem2Rej, nPreRej, ex ? "EXHAUSTS" : "ACCEPTS", surv);
    for (int d = 1; d <= 8; d++) printf(" %lld", cnt[d]);
    printf("  cpu=%.1fs (build %.1f search %.1f)\n", (double)(clock() - c0) / CLOCKS_PER_SEC, tBuild, tSearch);
    for (auto& s : survivors) printf("  survivor %s\n", s.c_str());
    if (maxMode) printf("  MAX target with a survivor = %d (search started at %d), best %s\n", BEST, T, BESTCONF.c_str());
    return 0;
  }
  for (int k = k0; k <= k1; k++) {
    clock_t c0 = clock();
    auto reps = orbit_reps(k);
    B = (Bov >= 0) ? Bov : defaultB(k);
    T = (Tov >= 0) ? Tov : (64 * k) / 27 + 1;
    NEED = T - 8 * B;
    printf("k=%d masks=%lld orbits=%zu (sum of orbit sizes checked, orbit*stab=303264 checked) b=%d t=%d need=%d\n", k,
           binom(27, k), reps.size(), B, T, NEED);
    fflush(stdout);
    long long cnt[10] = {0}, surv = 0;
    long long totOpts = 0;
    int nAcc = 0;
    int kBest = T - 1; string kBestConf; u32 kBestMask = 0;
    for (size_t r = 0; r < reps.size(); r++) {
      if (useStab) {
        STAB.clear();
        for (auto& g : GRP) if (applyp(g, reps[r].rep) == reps[r].rep) STAB.push_back(g);
      }
      long long c1[10] = {0}, s1 = 0;
      clock_t cc = clock();
      MAXSTART = kBest;
      bool ex = search_mask(reps[r].rep, c1, s1);
      totOpts += OPTS.size();
      for (int d = 0; d < 10; d++) cnt[d] += c1[d];
      surv += s1;
      if (!ex) nAcc++;
      if (maxMode && BEST > kBest) { kBest = BEST; kBestConf = BESTCONF; kBestMask = reps[r].rep; }
      if (verbose || (!ex && !maxMode)) {
        printf("  rep %u stab=%lld options=%zu groups=%zu %s counts", reps[r].rep, reps[r].stab, OPTS.size(), GROUPS.size(),
               maxMode ? "max" : (ex ? "exhausts" : "SURVIVOR"));
        for (int d = 1; d <= 6; d++) printf(" %lld", c1[d]);
        if (maxMode) printf(" best=%d", BEST);
        printf(" cpu=%.1fs (build %.1f search %.1f)\n", (double)(clock() - cc) / CLOCKS_PER_SEC, tBuild, tSearch);
        for (auto& s : survivors) printf("    survivor %s\n", s.c_str());
        fflush(stdout);
      }
    }
    printf("RESULT k=%d b=%d t=%d : %s (masks with survivors: %d of %zu) options=%lld counts", k, B, T,
           surv == 0 ? "EXHAUSTS" : "SURVIVORS", nAcc, reps.size(), totOpts);
    for (int d = 1; d <= 8; d++) printf(" %lld", cnt[d]);
    printf("  cpu=%.1fs\n", (double)(clock() - c0) / CLOCKS_PER_SEC);
    if (maxMode) printf("MAX k=%d b=%d : largest target with a survivor over all masks = %d (search started at %d), mask %u %s\n", k, B,
                        kBest, T, kBestMask, kBestConf.c_str());
    fflush(stdout);
  }
  return 0;
}
