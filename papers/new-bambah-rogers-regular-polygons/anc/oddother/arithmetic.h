// Interval arithmetic. IEEE binary64 operations, nearest, one representable step out.
// No fast math, FMA contractions or flush to zero.
#pragma once
#include <array>
#include <bit>
#include <cmath>
#include <cstdlib>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <cfenv>
#include <limits>
#define CHECK(test) do{ if(!(test)){fprintf(stderr,"STOP line %d, %s\n",__LINE__,#test); std::exit(1);} }while(0)
using std::min;
using std::max;
using std::array;
using std::abs;
using u64=uint64_t;
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
inline double inc(double a){
    CHECK(std::isfinite(a));
    if(a==0)return std::numeric_limits<double>::denorm_min();
    return std::bit_cast<double>(std::bit_cast<u64>(a)+(a>0?u64(1):u64(-1)));
}
inline double dec(double a){return -inc(-a);}
struct B {
    double l,r;
    B(double x=0):l(x),r(x){}
    B(double a,double b):l(a),r(b){CHECK(a<=b);}
    double norm()const{return max(-l,r);}
    double mid()const{return (l+r)*0.5;}
    B clip(B b)const{return {max(l,b.l),min(r,b.r)};}
};
inline B ball(double r){return {-r,r};}
inline B operator-(B a){return {-a.r,-a.l};}
inline B operator+(B a,B b){return {dec(a.l+b.l),inc(a.r+b.r)};}
inline B operator-(B a,B b){return {dec(a.l-b.r),inc(a.r-b.l)};}
inline B operator*(B a,B b){
    double ll=a.l*b.l,lr=a.l*b.r,rl=a.r*b.l,rr=a.r*b.r;
    return {dec(min(min(ll,lr),min(rl,rr))),inc(max(max(ll,lr),max(rl,rr)))};
}
inline B recip(B a){CHECK(a.l*a.r>0); return {dec(1/a.r),inc(1/a.l)};}
inline B operator/(B a,B b){return a*recip(b);}
inline B square(B a){
    double sz=a.norm(),sm=max(a.l,-a.r);
    return {sm<=0?0:max(0.,dec(sm*sm)),inc(sz*sz)};
}
inline B root(B a){CHECK(a.r>=0);return {a.l<=0?0:dec(std::sqrt(a.l)),inc(std::sqrt(a.r))};}
inline B unite(B a,B b){return {min(a.l,b.l),max(a.r,b.r)};}
struct V {
    B x,y;
    V turn()const{return {-y,x};}
    V center()const{return {x.mid(),y.mid()};}
};
inline V operator-(V a){return {-a.x,-a.y};}
inline V operator+(V a,V b){return {a.x+b.x,a.y+b.y};}
inline V operator-(V a,V b){return {a.x-b.x,a.y-b.y};}
inline V operator*(V a,B s){return {a.x*s,a.y*s};}
inline B inner(V a,V b){return a.x*b.x+a.y*b.y;}
inline B wedge(V a,V b){return a.x*b.y-a.y*b.x;}
inline B length(V a){return root(square(a.x)+square(a.y));}
inline V unit(V a){return a*recip(length(a));}
inline V times(V a,V b){return {a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};}
inline V mirror(V a){return {a.x,-a.y};}
inline V power(V a,int k){
    CHECK(k>0); if(k==1)return a;
    V b=power(times(a,a),k/2);
    return k%2? times(a,b):b;
}
// Only for fixed directions. |x|<=7. Direct Taylor, 7^51/51!<1e-21.
inline V polar(B x){
    CHECK(x.norm()<=7);
    B c=1,s=x,a=1,b=x,z=-square(x);
    for(int j=2;j<=50;j+=2){
        a=a*z/(j*(j-1)); b=b*z/(j*(j+1));
        c=c+a; s=s+b;
    }
    return {c+ball(1.e-20),s+ball(1.e-20)};
}
// pi via Machin. Alternating series, next term <=5^-41/41.
inline B atanInv(int d){
    B y=recip(d),z=-square(y),w=y;
    for(int j=3;j<=39;j+=2){y=y*z; w=w+y/j;}
    return w+ball(1e-28);
}
inline B piBound(){return 16*atanInv(5)-4*atanInv(239);}
inline void show(const char* name,B b){printf("  %s [%.17g, %.17g]\n",name,b.l,b.r);}
