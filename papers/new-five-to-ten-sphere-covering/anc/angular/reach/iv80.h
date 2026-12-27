// Extended precision intervals in midpoint-radius form. Compile -ffp-contract=off, no fast-math.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <cmath>
#include <limits>
#include <array>
#include <algorithm>
#include <vector>
#include "coef.h"
static_assert(std::numeric_limits<long double>::is_iec559);
static_assert(std::numeric_limits<long double>::digits >= 64,"64 significand bits required");
constexpr long double rnd=0x1p-62, pad=1e-280, up=1.00000000000000001L;
inline long double ab(long double x){return std::abs(x);}
struct I {
    long double m,r;
    I(long double x=0,long double y=0):m(x),r(y){}
    long double mag()const{return (ab(m)+r+pad)*up;}
    long double hi()const{return m+up*(2*rnd*ab(m)+r+pad);}
    long double lo()const{return m-up*(2*rnd*ab(m)+r+pad);}
    I widen(long double e)const{return I(m,(r+e+pad)*up);}
};
inline I operator+(I a,I b){long double c=a.m+b.m; return {c,(a.r+b.r+ab(c)*rnd+pad)*up};}
inline I operator-(I a){return {-a.m,a.r};}
inline I operator-(I a,I b){return a+(-b);}
inline I operator*(I a,I b){long double c=a.m*b.m;return {c,(a.r*(ab(b.m)+b.r)+ab(a.m)*b.r+ab(c)*rnd+pad)*up};}
inline I inv(I a){
    long double d=ab(a.m)-a.r;
    if(!(d>1e-50)) {printf("inv refused %.10Lg +/- %.4Lg\n",a.m,a.r);std::abort();}
    long double c=1/a.m;
    return {c,up*(ab(c)*(a.r/d+rnd)+pad)};
}
inline I operator/(I a,I b){return a*inv(b);}
inline void operator+=(I& a,I b){a=a+b;}
inline void operator-=(I& a,I b){a=a-b;}
inline void operator*=(I& a,I b){a=a*b;}
inline I ipow(I a,int k){
    assert(k>=0); I b(1);
    while(k){if(k%2)b*=a;k/=2;if(k)a*=a;}return b;
}
inline I hull(I x,I y){
    long double u=std::min(x.lo(),y.lo()),v=std::max(x.hi(),y.hi());
    long double a=(u+v)*.5;return {a,(std::max(ab(a-u),ab(a-v))+pad)*up};
}
inline I box(long double a,long double b){return hull(I(a),I(b));}
constexpr long double PI0=3.14159265358979323846L;
const I PI(PI0,3e-19), SQ(1.25331413731550025120788L,3e-19);
I cospi(int a,int b){ // cos(pi*a/b)
    a%=2*b;if(a<0)a+=2*b;
    a=std::min(a,2*b-a); if(2*a>b)return -cospi(b-a,b);
    I x=ipow(a*PI/b,2);
    I y(1);
    for(int j=14;j>=1;j--)y=1-x*y/((2*j-1)*(2*j));
    return y.widen(1e-25); // (pi/2)^30/30! < 1e-25
}
I exp_tiny(I x){
    assert(x.mag()<.05);
    I y(1);for(int j=12;j>=1;j--)y=1+y*x/j;
    return y.widen(1e-25);
}
// log-Gamma Stirling terms B_{2j}/(2j(2j-1)).
const I logc[]={I(1)/12,-I(1)/360,I(1)/1260,-I(1)/1680,I(1)/1188,-I(691)/360360,I(1)/156,-I(3617)/122400,I(43867)/244188,-I(174611)/125400,I(854513)/63756,-I(236364091)/1506960,I(8553103)/3900};
template<class V> V stir(V t,int terms=13){
    V y(0);
    for(int i=terms-1;i>=0;i--)y=y*t*t+logc[i]*(1-(1<<(2*i+2)));
    return t*y;
}
I wallis(I t,bool analytic=false){
    I w=stir(t); if(!analytic)w=w.widen(2e-25);
    return SQ*exp_tiny(w)/(1-t);
}
int comb(int n,int k){
    if(k<0||k>n)return 0;
    int c=1;for(int j=0;j<k;j++)c=c*(n-j)/(j+1);
    return c;
}
constexpr int ND=3*D+4;
struct Coeff{
    I L,H[D+1],C[D+1],B[D+1];
    void read(I *w){
        L=w[0];for(int j=0;j<=D;j++){H[j]=w[1+j];C[j]=w[2+D+j];B[j]=w[3+2*D+j];}
    }
};
Coeff grid(int a,int b,int c,int d){
    I x[NR],y[NT],w[ND]={};
    for(int i=0;i<NR;i++)x[i]=cospi(i*a,b);
    for(int i=0;i<NT;i++)y[i]=cospi(i*c,d);
    for(int i=0;i<NR;i++)for(int j=0;j<NT;j++){
        I z=x[i]*y[j];
        for(int k=0;k<ND;k++)w[k]+=z*co[i][j][k];
    }
    Coeff h;h.read(w);return h;
}
struct Integrals {
    I t,q[D+5][D+5]={};
    Integrals(I t,bool analytic=false): t(t) {
        q[0][0]=wallis(t,analytic);q[1][0]=PI/2/(1-t)/q[0][0];
        for(int m=1;m<=D+4;m++){
            I u=inv(1+t*(m-2));
            if(m>=2)q[m][0]=q[m-2][0]*(1+t*(m-3))*u;
            q[m][1]=u;
            for(int j=2;j<=m;j++)q[m][j]=(j-1)*q[m-2][j-2]*u;
        }
    }
    void coeff(int m,int j,I *w,int ord){
        w[0]=q[m][j];w[1]=-(1+m*t)*q[m+2][j+1];
        for(int l=0;l+2<=ord;l++)
            w[l+2]=w[l]*(1+(m-j+l-1)*t)*(j+l+1)/((l+1)*(l+2));
    }
};
void record(long double &a,long double b){
    if(!(b>=0 && std::isfinite(b)))std::abort();
    a=std::max(a,b);
}
