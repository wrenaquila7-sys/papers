// Section 9. Time is in units of 1/S, volume in units of 1/G.
// For each (q,s,b), either cover the integer interval [0,M] by
// exclusions or print lower bounds for use in the list calculations.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <vector>

using namespace std;
using Integer = long long;
using Wide = __int128;
constexpr Integer G = 1000000000;
int failures = 0;

Wide cube(Integer x) { return Wide(x) * x * x; }
Integer ceilRatio(Integer n, Integer d) {
    assert(n >= 0 && d > 0);
    return (n + d - 1) / d;
}
Integer contract(Integer volume, Integer small, Integer large) {
    assert(0 < small && small <= large);
    return Integer(volume * cube(small) / cube(large));
}

struct Profile {
    Integer q, s, b, Q, A, M, S, d, end;
    Wide denom;
    Profile(int r, int gap, int width):
        q(r), s(r+gap), b(width), Q(q*q*q), A(s*s*s), M(A-Q),
        S((q <= 22 ? 6000 : 1000) * b), d(q*S/b), end(2*S + d),
        denom(cube(S) * 6 * q) {
        assert(b*d == q*S && q <= 255 && s <= 262 && S <= 263000);
    }

    // Exact numerator of F(x/S), including the constant extension.
    Wide mass(Integer x) const {
        if (x <= 0) return 0;
        if (x >= end) return denom;
        if (2*x > end) return denom - mass(end-x);
        Wide n = cube(x);
        if (x > d) n -= cube(x-d);
        if (x > S) n -= 2*cube(x-S);
        return b*n;
    }
    Integer value(Integer x) const { return Integer(mass(x)*G/denom); }
    Integer inverse(Integer v) const {
        Integer lo = 0, hi = end+1;
        while (hi > lo+1) {
            Integer z = (lo+hi)/2;
            if (mass(z)*G <= denom*v) lo = z;
            else hi = z;
        }
        return lo;
    }

    // For I >= i and v(ell) >= f/G, bisect the necessary inequalities.
    // The second test is used only if ell is at least the receiving time.
    Integer needed(Integer i, Integer f, Integer gap, bool second) const {
        Integer lo = 0, hi = end;
        while (hi > lo+1) {
            Integer z = (lo+hi)/2;
            Wide here = mass(z), later = mass(z+gap);
            if (G*(A*here - Q*later) < denom*i*f ||
                (second && (A-i)*here < Q*later)) lo = z;
            else hi = z;
        }
        return value(lo);
    }

    int compute(int mesh, int passes, bool intervals) const {
        vector<Integer> t;
        for (int j=0; j <= 2*mesh; ++j) {
            Integer x = S + j*S/mesh;
            for (int a=0; a <= 3; ++a) {
                t.push_back(x);
                x = ceilRatio(q*S+x, s);
            }
        }
        t.push_back(ceilRatio(q*S,s-1));
        if (s > q+1) t.push_back(ceilRatio(q*S,q+1));
        sort(t.begin(),t.end());
        t.erase(unique(t.begin(),t.end()),t.end());
        const int n = int(t.size());
        const int one = int(lower_bound(t.begin(),t.end(),S)-t.begin());
        assert(t[one] == S && t.back() == 3*S && n <= 102);

        // At ell=t[j]/S find a receiver for (q+ell)/s and a
        // predecessor for 1+ell/q. Both growth durations round down.
        vector<int> receiver(n), prev(n);
        vector<Integer> dt(n), extra(n), initial(n);
        for (int j=0; j<n; ++j) {
            Integer x = t[j], y = ceilRatio(q*S+x,s), z = S+x/q;
            receiver[j] = int(lower_bound(t.begin(),t.end(),y)-t.begin());
            prev[j] = int(upper_bound(t.begin(),t.end(),z)-t.begin())-1;
            assert(receiver[j] < n && prev[j] >= 0);
            dt[j] = (s-q)*(q*S+x)/(q*s);
            extra[j] = z-t[prev[j]];
            initial[j] = value(x);
        }
        int calls = 0;
        auto test = [&](auto&& self, Integer i, Integer hi) -> void {
            ++calls;
            auto L = initial;
            for (int turn=0; turn<passes; ++turn) {
                for (int j=n-1; j>=0; --j) {
                    int l = prev[j], u = receiver[j];
                    Integer y = max(L[l],value(inverse(L[l])+extra[j]));
                    L[u] = max({L[u],needed(i,L[j],dt[j],j>=u),(i*L[j]+Q*y)/A});
                }
                for (int j=n-2; j>=0; --j)
                    L[j] = max(L[j],contract(L[j+1],t[j],t[j+1]));
                Integer offset = 0;
                for (int j=0; j<n; ++j) {
                    offset = max(offset,inverse(L[j])-t[j]);
                    L[j] = max(L[j],value(t[j]+offset));
                    assert(0 < L[j] && L[j] <= G);
                }
            }
            // Tile inequality. Bound v(1-z/q) using time one
            // and both neighbours of 1-z/q on the stored grid.
            Integer count = q;
            for (int j=0; j<n; ++j) {
                Integer x = q*S-t[j];
                Integer v = contract(L[one],x,q*S);
                int l = int(upper_bound(t.begin(),t.end(),x/q)-t.begin());
                if (l > 0) v = max(v,L[l-1]);
                if (l <= one) v = max(v,contract(L[l],x,q*t[l]));
                count = max(count,Q-(G-v)*Q/L[j]);
            }
            // The two lower count estimates of Section 3.
            Integer h = s-q;
            if (h == 1)
                count = max(count,min(ceilRatio(Q*i,M),q*(q+1)*(q+2)/6));
            else if (b == q)
                count = max(count,min(ceilRatio(i,2),(q+1)*(q+2)*(q+3)/6-q-3));
            Integer V = max(G/6,L[one]);
            if (!intervals) {
                printf("%lld %lld %lld %lld %lld %lld\n",q,s,b,i,V,count);
                return;
            }

            // Sufficiency tests on every increase from i through hi.
            Integer H = q*q*hi - (s*s-q*q)*count;
            if (b == q) {
                if (6*V > 5*G || Wide(G)*H <= Wide(q*q*h*s*s)*V) return;
            } else {
                Integer loD = M-hi, upD = M-i;
                if (H < q*q*(h*s*s+1) || upD < h+s*h*(h+3)/2) return;
                if (h == 1) {
                    Integer J = min(2*q-1,3*((upD-s)/(s+1)));
                    if (6*V > 5*G && 2*J*G+4*q*q*(G-V) < (loD+1)*G) return;
                }
            }
            if (i == hi) {
                fprintf(stderr,"left %lld %lld %lld %lld %lld %lld\n",q,s,b,i,V,count);
                ++failures;
                return;
            }
            Integer mid = (i+hi)/2;
            self(self,i,mid);
            self(self,mid+1,hi);
        };
        if (intervals) test(test,0,M);
        else for (Integer i=0; i<=M; ++i) test(test,i,i);
        return calls;
    }
};

int main() {
    Integer calls=0, profiles=0, rows=0;
    for (int q=4; q<256; ++q) for (int h=1; h<=7; ++h) {
        if (cube(q+h)>=4*cube(q) || q==2*h || q==3*h) continue;
        for (int b : {q,q+h+1}) {
            bool intervals = h>=3 || (h==2 && (b>q || q>=14))
                                  || (h==1 && q>=(b==q ? 22 : 18));
            Profile g(q,h,b);
            if (intervals) calls += g.compute(q<=22 ? 5 : 2,3,true);
            else rows += g.compute(12,4,false);
            ++profiles;
        }
        if (failures>50) return 1;
    }
    fprintf(stderr,"%lld profiles, %lld rows, %lld interval tests, %d failures\n",
            profiles,rows,calls,failures);
    assert(profiles==3454 && rows==21874 && calls==52864);
    return failures!=0;
}
