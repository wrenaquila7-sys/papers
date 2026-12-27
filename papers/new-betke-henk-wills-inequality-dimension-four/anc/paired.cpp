// Section 7. Lower bounds for the integrals between charged slices.
// The two halves use different directions when advantageous.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;

constexpr int S = 100000, N = 42;
using List = array<int,3>;   // a zero in the last slot means two types
int B[16], G[16], H[16][16], bound[16][N][N];
long long pairs = 0, matchings = 0;

int halfBound(List x, List y, List match) {
    int shared = 0, first = 0, second = 0;
    for (int i=0; i<3; ++i) if (x[i]) {
        if (match[i] >= 0) shared = max(shared,H[x[i]][y[match[i]]]);
        else if (x[i] >= first) {
            second = first;
            first = x[i];
        } else second = max(x[i],second);
    }
    // With two opposite types, put the possible exception at the
    // largest unmatched size. The largest of the others still gives G.
    int unmatched = y[2] ? G[first] : max(B[first],G[second]);
    return max(shared,unmatched);
}

void visit(List x, List y, List match, List reverseMatch,
           int j, bool shared, int& result) {
    if (j == 3) {
        if (!shared && x[2] && y[2]) return;
        int v = halfBound(x,y,match) + halfBound(y,x,reverseMatch);
        result = min(result,v);
        ++matchings;
        return;
    }
    visit(x,y,match,reverseMatch,j+1,shared,result);
    if (!x[j]) return;
    for (int l=0; l<3; ++l) if (y[l] && reverseMatch[l]<0) {
        reverseMatch[l] = j;
        match[j] = l;
        visit(x,y,match,reverseMatch,j+1,true,result);
        reverseMatch[l] = -1;
    }
}

int main() {
    for (int q=4; q<=14; ++q) {
        for (auto& t:bound) for (auto& row:t) for (auto& x:row) x=4*S;
        vector<List> lists;
        for (int x=1; x<q; ++x) {
            for (int y=x; y<q; ++y) {
                lists.push_back({x,y,0});
                for (int z=y; z<q; ++z) lists.push_back({x,y,z});
            }
            // Each half bound is rounded down separately.
            B[x] = S*(3*q+8*(11*q+7*(x-1)))/(192*q);
            int delta = q+1-x;
            G[x] = int(1LL*S*(147*q*(q+delta)-64*delta*delta)/(192*q*(q+delta)));
            assert(B[x] <= G[x]);
            for (int y=1; y<q; ++y) H[x][y] = S*(4*q+3*x+y-4)/(8*q);
        }
        for (auto x:lists) for (auto y:lists) if (x<=y) {
            int k = max({x[1],x[2],y[1],y[2]});
            int i = x[0]+x[1]+x[2], j = y[0]+y[1]+y[2];
            int v = 4*S;
            visit(x,y,{-1,-1,-1},{-1,-1,-1},0,false,v);
            ++pairs;
            assert(v>=S && v<=2*S);
            bound[k][i][j] = bound[k][j][i] = min(v,bound[k][i][j]);
        }
        // Minimum over size caps at most k and sums at least i and j.
        for (int k=1; k<q; ++k) {
            const int cap = 3*k;
            for (int i=cap; i>0; --i) for (int j=cap; j>0; --j) {
                int& e = bound[k][i][j];
                e = min({e,bound[k][i+1][j],bound[k][i][j+1],bound[k-1][i][j]});
                assert(e>=S && e<=2*S);
                if (i<=j) printf("%d %d %d %d %d\n",q,k,i,j,e);
            }
        }
    }
    fprintf(stderr,"%lld list pairs and %lld matchings\n",pairs,matchings);
    assert(pairs==392920 && matchings==10277388);
}
