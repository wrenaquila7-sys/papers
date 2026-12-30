#pragma once
// Fixed denominator 2^42. All shifts of negative signed integers use C++20 floor.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <climits>
#include <ctime>
#include <numeric>
#include <vector>
#include <utility>
#include <tuple>
#include <bit>
#include <iostream>
#ifdef NDEBUG
#error "Assertions must be active"
#endif
using namespace std;
using Z=int64_t; using W=__int128_t;
constexpr int sh=42;
constexpr Z K=Z(1)<<sh;
Z narrow(W x){assert(x>INT64_MIN&&x<=INT64_MAX);return Z(x);}
Z down(W x){return narrow(x>>sh);}
Z up(W x){return narrow(-((-x)>>sh));}
Z flo(W x,Z d){assert(d>0);return narrow(x>=0?x/d:-((-x+d-1)/d));}
Z cei(W x,Z d){return -flo(-x,d);}
Z mp(Z x,Z y){return up(W(x)*y);}
Z rat(Z x,Z y){return flo(W(x)*K,y);}
Z rup(Z x,Z y){return cei(W(x)*K,y);}
Z isqrt(W x){
    if(!x)return 0;
    assert(x>0);
    // The floating estimate does not enter any comparison without a checked bracket.
    Z a=Z(sqrt(double(x)));
    if(W(a)*a>x)--a;
    if(W(a+1)*(a+1)<=x)++a;
    assert(a>=0&&W(a)*a<=x&&W(a+1)*(a+1)>x);
    return a;
}
constexpr Z PI=13816870609430; // floor(2^42*pi), see test below
struct I{Z l,h;
    I(Z l=0,Z h=0):l(l),h(h){assert(l<=h);}
    Z norm()const{return max(h,-l);}
};
I operator+(I x,I y){return {x.l+y.l,x.h+y.h};}
I operator-(I x){return {-x.h,-x.l};}
I operator-(I x,I y){return x+(-y);}
I operator*(I x,I y){
    W a=W(x.l)*y.l,b=W(x.l)*y.h,c=W(x.h)*y.l,d=W(x.h)*y.h;
    return {down(min({a,b,c,d})),up(max({a,b,c,d}))};
}
I hull(I x,I y){return {min(x.l,y.l),max(x.h,y.h)};}
I pt(Z x){return {x,x};}
I pad(Z x){return {-x,x};}
I frac(Z n,Z d){Z r=rat(n,d);return {r,r+1};}
I fracpi(Z n,Z d){I x=frac(n,d);return I(PI,PI+1)*x;}
I rt(I x){return {isqrt(W(x.l)*K),isqrt(W(x.h)*K)+1};}
I imin(I a,I b){return {min(a.l,b.l),min(a.h,b.h)};}
I imax(I a,I b){return -imin(-a,-b);}
I divpos(I x,I y){
    assert(y.l>0);
    return {rat(x.l,(x.l>=0?y.h:y.l)),rup(x.h,(x.h>=0?y.l:y.h))};
}
I ipi(PI,PI+1);
I halfpi=fracpi(1,2);
I atanSmall(I x,int n){
    // x in [0,.415], n odd. n>=31, tail < 2^-42.
    assert(x.l>=0&&x.h<=rat(415,1000)&&n>=31&&n%2==1);
    I w=-x*x,r=frac(1,n);
    for(int j=n-2;j>0;j-=2)r=frac(1,j)+w*r;
    return r*x+pad(1);
}
I atanUnit(I a){
    assert(a.l>=0&&a.h<=K);
    I x=divpos(a,pt(K)+rt(pt(K)+a*a));
    return pt(2*K)*atanSmall(x,35);
}
constexpr int chunks=512;
I atanTab[chunks+1];
void setupAngles(){
    // Machin formula. The first 21 terms at x=1/q rounded down in
    // absolute value. For q>=5 the first omitted term is less than 2^-80.
    auto atanReciprocal=[](int q){
        W v=W(1)<<80,s=0;
        for(int i=0;i<21;i++){
            v/=q;if(i)v/=q;
            s+=(i%2?-1:1)*(v/(2*i+1));
        }
        return s;
    };
    W t=16*atanReciprocal(5)-4*atanReciprocal(239);
    assert((W(PI)<<(80-sh))<t-440&&t+440<(W(PI+1)<<(80-sh)));
    for(int j=0;j<=chunks;j++)atanTab[j]=atanUnit(pt((K/chunks)*j));
}
I anglePt(Z x,Z y){
    // atan2(y,x) with y positive
    assert(y>0);Z ax=abs(x),a=min(ax,y),b=max(ax,y);
    int j=int(W(a)*chunks/b);
    I e=atanTab[j];
    W p=W(a)*chunks-W(b)*j;
    Z q=narrow(W(b)*chunks+W(a)*j);
    Z z=flo(p*K,q);
    assert(z>=0&&z<=K/chunks);
    I t(z,z+1);
    // atan(t) between t-t^3/3 and t-t^3/3+t^5/5
    e=e+t-t*t*t*frac(1,3)+I(0,1);
    if(ax<y)e=halfpi-e;
    return x<0?ipi-e:e;
}
// Taylor model on [-1,1]^D. c[0] constant, D linear coordinates,
// quadratic entries (j,i) with j<=i and no factor of two. Absolute error e.
#ifndef MIXDIM
#define MIXDIM 5
#endif
constexpr int D=MIXDIM;
constexpr int quad(int i,int j){return 1+D+i*(i+1)/2+j;}
constexpr int L=quad(D,0);
constexpr int cornerCount=1<<D;
struct J{
    Z c[L],e;
    explicit J(Z x=0):c{x},e(0){}
    explicit J(I i):J(i.l){e=i.h-i.l;}
    Z v()const{return c[0];}
    Z ln()const{
        Z s=0;for(int i=1;i<=D;i++)s+=abs(c[i]);return s;
    }
    Z hn()const{
        Z s=e;for(int i=1+D;i<L;i++)s+=abs(c[i]);return s;
    }
    Z rad()const{return ln()+hn();}
    Z lo()const{return c[0]-rad();}
    Z hi()const{return c[0]+rad();}
    I span()const{Z r=rad();return {c[0]-r,c[0]+r};}
    Z bound()const{return abs(v())+rad();}
};
J var(int j,I x,I r){J t(x);t.c[j+1]=r.l;t.e+=r.h-r.l;return t;}
J box(int j,I x){
    Z r=(x.h-x.l+1)/2;
    return var(j,pt(x.l+r),pt(r));
}
J operator-(J a){
    for(Z& x:a.c)x=-x;
    return a;
}
J operator+(const J& a,const J& b){
    J p;
    for(int i=0;i<L;i++)p.c[i]=a.c[i]+b.c[i];
    p.e=a.e+b.e;return p;
}
J operator-(const J& a,const J& b){
    J p;
    for(int i=0;i<L;i++)p.c[i]=a.c[i]-b.c[i];
    p.e=a.e+b.e;return p;
}
J operator*(int n,const J& a){
    J r;
    for(int i=0;i<L;i++)r.c[i]=n*a.c[i];
    r.e=abs(n)*a.e;return r;
}
J operator*(I x,const J& a){
    J r;
    for(int i=0;i<L;i++)r.c[i]=down(W(x.l)*a.c[i]);
    r.e=L+mp(abs(x.l),a.e)+mp(x.h-x.l,a.bound());return r;
}
J operator*(const J& a,const J& b){
    J r;
    Z x=a.v(),y=b.v(),l=a.ln(),m=b.ln(),s=a.hn(),t=b.hn();
    r.c[0]=down(W(x)*y);
    for(int i=0;i<D;i++)r.c[i+1]=down(W(x)*b.c[i+1]+W(y)*a.c[i+1]);
    for(int i=0;i<D;i++)for(int j=0;j<=i;j++){
        int k=quad(i,j);
        W v=W(x)*b.c[k]+W(y)*a.c[k]+W(a.c[i+1])*b.c[j+1];
        if(i!=j)v+=W(a.c[j+1])*b.c[i+1];
        r.c[k]=down(v);
    }
    r.e=L+up(W(abs(x))*b.e+W(abs(y))*a.e+W(l)*t+W(m)*s+W(s)*t);
    return r;
}
J sq(const J& p){return p*p;}
J sqrtJ(const J& x){
    Z v=x.v(),r=isqrt(W(v)*K),l=x.ln(),s=x.hn();
    assert(v>l+s&&r>0);
    Z gap=up(W(v)*K-W(r)*r);
    Z dl=l+s+gap;
    Z delta=rup(dl,r+isqrt(W(v-l-s)*K));
    // L1, Q1 solve the linear and quadratic Taylor equations at r.
    J a(r);Z norm=0;
    for(int i=1;i<=D;i++){
        a.c[i]=rat(x.c[i],2*r);
        norm+=abs(a.c[i]);
    }
    // 2r*(sqrt(x)-r-L1) = x0-r^2 + Hx + rounding - (sqrt(x)-r)^2
    Z d1=D+rup(s+gap+mp(delta,delta),2*r);
    for(int i=0;i<D;i++)for(int j=0;j<=i;j++){
        int k=quad(i,j);
        a.c[k]=flo(W(x.c[k])*K-W(i==j?1:2)*a.c[1+i]*a.c[1+j],2*r);
    }
    a.e=L+rup(x.e+gap+mp(delta+norm,d1),2*r);
    return a;
}
J angleJ(const J& p,const J& q){
    Z x=p.v(),y=q.v();assert(y>0);
    Z z=down(W(x)*x+W(y)*y);assert(z>0);
    I u=divpos(pt(x),I(z,z+1)),v=divpos(pt(y),I(z,z+1));
    J t=p,s=q;t.c[0]=s.c[0]=0;
    J g=u*s-v*t, b=u*t+v*s;
    J r=g-b*g;
    Z m=rt(pt(mp(t.rad(),t.rad())+mp(s.rad(),s.rad()))).h;
    Z d=rup(m,isqrt(W(x)*x+W(y)*y));
    if(d>=K)throw 1;
    r.c[0]=0; // both g and b have exactly zero stored constant
    r.e+=rup(mp(mp(d,d),d),3*(K-d));
    return r+J(anglePt(x,y));
}
pair<I,I> sincosPt(Z x){
    assert(x>=0&&x<=4*K);
    I v=-pt(x)*pt(x),s=pt(K),c=pt(K);
    for(int i=32;i>=2;i-=2){
        s=pt(K)+v*s*frac(1,i*(i+1));c=pt(K)+v*c*frac(1,i*(i-1));
    }
    return {pt(x)*s+pad(1),c+pad(1)};
}
pair<J,J> sincosJ(const J& t){
    auto [s,c]=sincosPt(t.v());
    J u=t;u.c[0]=0;
    Z d=u.rad();
    J a=J(K)-frac(1,2)*sq(u);
    J w=s*a+c*u,y=c*a-s*u;
    Z e=cei(mp(mp(d,d),d),6);
    w.e+=e;y.e+=e;
    return {w,y};
}
