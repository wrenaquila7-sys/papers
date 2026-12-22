// rowcheck.cpp : a control for search/band.cpp. It includes that program (with its main renamed) and feeds its own
// routines with the rows of lattice-convex sets that exist. For every set of the input list and each of six linear
// forms it computes the representatives modulo 4, the rows and their labels, and checks:
//   (1) every row with at least five positions passes the single-row test finish(), that is, it is admissible,
//   (2) placing all these rows into one state, in three different orders, is never rejected,
//   (3) afterwards required[q] <= T_q <= allowed[q] and Y_{q,i} <= slots[q][i] hold for the true sets T_q and Y_{q,i}.
// Rows with exactly six positions are left out when the set has at least 23 classes modulo 3, because the plane test
// of the search rejects such rows and is valid for them only up to 22 classes.
// Input: one set per line, "name n x1 y1 z1 ... xn yn zn". Build: g++ -std=c++17 -O3 rowcheck.cpp -o rowcheck
#define main band_main
#include "../search/band.cpp"
#undef main
#include <fstream>
#include <sstream>
#include <map>
#include <set>

static int mod(long a, int m) { long r = a % m; return int(r < 0 ? r + m : r); }
int lab(long x, long y, long z) { return mod(x,3) + 3*mod(y,3) + 9*mod(z,3); }

struct Real {
    string id; vector<array<long,3>> P;
};

int main(int argc, char** argv) {
    init(); actions();
    if (argc < 2) { cerr << "usage: rowcheck sets.tsv\n"; return 2; }
    ifstream in(argv[1]);
    string line; vector<Real> sets;
    while (getline(in, line)) {
        istringstream ss(line); Real r; int n; ss >> r.id >> n; r.P.resize(n);
        for (auto& p : r.P) ss >> p[0] >> p[1] >> p[2];
        sets.push_back(r);
    }
    // linear forms with integer coefficients, injective on each set because the coordinates are small
    const long M = 10007;
    vector<array<long,3>> funcs = {{1,M,M*M},{M*M,1,M},{M,M*M,1},{-1,M,-M*M},{M*M,-M,1},{-M,-1,M*M}};
    long nT1=0,fT1=0,nT2=0,fT2=0,nInv=0,fInv=0,nPlanar=0;
    for (auto& R : sets) {
        Mask o = 0;
        for (auto& p : R.P) o |= bit(lab(p[0],p[1],p[2]));
        int k = sizeOf(o);
        assert(5 <= k && k < 27);
        // the true sets T_p and Y_{p,i}
        array<Mask,8> T{}; array<array<Mask,8>,8> Y{};
        set<int> classes4;
        for (auto& p : R.P) {
            int par = 0, pos = 0;
            for (int c = 0; c < 3; c++) { int v = mod(p[c],4); par |= (v&1)<<c; pos |= ((v>>1)&1)<<c; }
            T[par] |= bit(lab(p[0],p[1],p[2])); Y[par][pos] |= bit(lab(p[0],p[1],p[2]));
            classes4.insert(8*par+pos);
        }
        long planarHere = 0;
        for (size_t fi = 0; fi < funcs.size(); fi++) {
            auto& F = funcs[fi];
            map<int, pair<long,int>> best; // class modulo 4 -> (value of the form, label)
            for (auto& p : R.P) {
                int c4 = mod(p[0],4) + 4*mod(p[1],4) + 16*mod(p[2],4);
                long f = F[0]*p[0] + F[1]*p[1] + F[2]*p[2];
                int l = lab(p[0],p[1],p[2]);
                auto it = best.find(c4);
                if (it == best.end() || f < it->second.first) best[c4] = {f, l};
            }
            array<Row,8> rows; array<int,8> hh{};
            for (int q = 0; q < 8; q++) { rows[q].label.fill(-1); rows[q].h = 0; }
            bool distinct = true;
            for (auto& [c4, fl] : best) {
                int v[3] = {c4 % 4, c4 / 4 % 4, c4 / 16};
                int par = 0, pos = 0;
                for (int c = 0; c < 3; c++) { par |= (v[c]&1)<<c; pos |= ((v[c]>>1)&1)<<c; }
                for (int i = 0; i < 8; i++) if (rows[par].label[i] == fl.second) distinct = false;
                rows[par].label[pos] = fl.second; hh[par]++;
            }
            if (!distinct) { cout << "LABELS NOT DISTINCT IN A ROW " << R.id << "\n"; return 1; }
            setup(o);
            for (int h = 0; h <= 8; h++) norm[h].clear();
            vector<int> big;
            for (int q = 0; q < 8; q++) {
                rows[q].h = hh[q];
                if (hh[q] >= 5 && !(hh[q] == 6 && k >= 23)) {
                    if (planar(T[q])) planarHere++;
                    size_t before = norm[hh[q]].size();
                    finish(rows[q]);
                    nT1++;
                    if (norm[hh[q]].size() == before) { fT1++; cout << "ROW REJECTED " << R.id << " k=" << k << " form " << fi << " row " << q << " h=" << hh[q] << "\n"; }
                    else big.push_back(q);
                }
            }
            if (big.empty()) continue;
            vector<vector<int>> orders = {big};
            vector<int> rv(big.rbegin(), big.rend()); orders.push_back(rv);
            vector<int> bys = big; stable_sort(bys.begin(), bys.end(), [&](int a, int b){ return hh[a] > hh[b]; }); orders.push_back(bys);
            for (auto& ord : orders) {
                State s; bool ok = true; nT2++;
                for (int q : ord) if (!s.insert(q, rows[q])) { ok = false; cout << "PLACEMENT REJECTED " << R.id << " k=" << k << " form " << fi << " at row " << q << "\n"; break; }
                if (!ok) { fT2++; continue; }
                nInv++;
                bool inv = true;
                for (int q = 0; q < 8; q++) {
                    if (s.required[q] & ~T[q]) inv = false;
                    if (T[q] & ~s.allowed[q]) inv = false;
                    if (s.row[q]) for (int i = 0; i < 8; i++) if (Y[q][i] & ~s.slots[q][i]) inv = false;
                }
                if (!inv) { fInv++; cout << "STATE NOT VALID " << R.id << " k=" << k << " form " << fi << "\n"; }
            }
        }
        nPlanar += planarHere;
        cout << R.id << " points " << R.P.size() << " N3 " << k << " N4 " << classes4.size() << " rows with labels in a plane (six forms) " << planarHere << "\n";
    }
    cout << "sets " << sets.size() << "\n";
    cout << "rows tested " << nT1 << " rejected " << fT1 << "\nplacements of all rows " << nT2 << " rejected " << fT2
         << "\nstates compared with the true sets " << nInv << " not valid " << fInv << "\nrows with labels in a plane " << nPlanar << "\n";
    return (fT1 || fT2 || fInv) ? 1 : 0;
}
