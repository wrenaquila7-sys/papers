// Adapted from marked/fixed.h, with three more decimal places.
// Fixed denominator 10^15. Intervals have signed 64-bit endpoints.
// Every product uses signed 128-bit intermediates. Run with assertions and -ftrapv.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <climits>
#include <utility>
#ifdef NDEBUG
#error Keep assertions
#endif
using namespace std;
using Z = int64_t;
using W = __int128_t;
constexpr Z K = 1000000000000000LL;
Z checked(W a) {
    assert(a>=-W(8)*K*1000 && a<=W(8)*K*1000);
    return Z(a);
}
Z lower(W a,Z b=K){
    assert(b>0);
    return checked(a>=0?a/b:-((-a+b-1)/b));
}
Z upper(W a,Z b=K){return -lower(-a,b);}
Z root(Z x){
    if(x<=0)return 0;
    W n=W(x)*K;
    uint64_t high=uint64_t(n>>64);
    int bits=high ? (128-__builtin_clzll(high)):(64-__builtin_clzll(uint64_t(n)));
    Z r=Z(1)<<((bits+1)/2);
    for(;;){
        Z u=(r+Z(n/r))/2;
        if(u>=r)break;
        r=u;
    }
    assert(W(r)*r<=n && W(r+1)*(r+1)>n);
    return r;
}
struct I{
    Z a,b;
    I(int n=0):a(checked(W(n)*K)),b(a){}
    I(Z a,Z b):a(a),b(b){assert(a<=b);}
    Z width() const{return b-a;}
    Z mid() const{return lower(W(a)+b,2);}
    Z absmax() const{return max(b,-a);}
};
using Six=array<I,6>; using Three=array<I,3>;
I point(Z x){return I(x,x);}
I q(Z n,Z d){return {lower(W(n)*K,d),upper(W(n)*K,d)};}
I operator+(I x,I y){return {checked(W(x.a)+y.a),checked(W(x.b)+y.b)};}
I operator-(I x){return {-x.b,-x.a};}
I operator-(I x,I y){return x+(-y);}
I operator*(I x,I y){
    W a=W(x.a)*y.a,b=W(x.a)*y.b,c=W(x.b)*y.a,d=W(x.b)*y.b;
    return {lower(min({a,b,c,d})),upper(max({a,b,c,d}))};
}
I operator*(int x,I y){
    if(x<0)return -((-x)*y);
    return {checked(W(x)*y.a),checked(W(x)*y.b)};
}
I operator/(I x,int d){return {lower(x.a,d),upper(x.b,d)};}
I operator/(I x,I y){
    assert(y.a>0);
    return {lower(W(x.a)*K,x.a<0?y.a:y.b),upper(W(x.b)*K,x.b<0?y.b:y.a)};
}
I sq(I x){
    Z l=max({x.a,-x.b,Z(0)}),h=x.absmax();
    return {lower(W(l)*l),upper(W(h)*h)};
}
I rt(I x){return {root(x.a),root(x.b)+1};}
I mx(I x,I y){return {max(x.a,y.a),max(x.b,y.b)};}
I mn(I x,I y){return -mx(-x,-y);}

