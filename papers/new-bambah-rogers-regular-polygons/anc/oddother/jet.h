// Jets with a real parameter. N=2 carries symmetric second derivatives.
// Series use interval coefficients and explicit common tail bounds for two derivatives.
#pragma once
#include "arithmetic.h"
static const B PI=piBound(), b=root(3)*.5;
struct Derivs{B f,d,h;};
constexpr int seriesLength=36;
enum Special{SINC,ATANC,ASINC};
B coeffs[3][seriesLength+1];
B trigcoef[2][10];
void populate(){
    B a=1;
    for(int i=0;i<=seriesLength;i++){
        if(i>0)a= -a/((2*i)*(2*i+1));
        coeffs[SINC][i]=a;
        coeffs[ATANC][i]=B(i%2?-1:1)/(2*i+1);
        if(i==0)coeffs[ASINC][0]=1;
        else coeffs[ASINC][i]=coeffs[ASINC][i-1]*B((2*i-1)*(2*i-1))/(2*i*(2*i+1));
        if(i<10){trigcoef[0][i]=a*(2*i+1);trigcoef[1][i]=a;}
    }
}
V cs(B x){
    if(x.r-x.l>=6.28)return {ball(1),ball(1)};
    int k=int(std::round(x.mid()/(PI.mid()*.5)));
    B t=B(x.mid())-PI*(k*.5);CHECK(t.norm()<0.79);
    B u=square(t),c=trigcoef[0][9],s=trigcoef[1][9];
    for(int i=8;i>=0;i--){c=c*u+trigcoef[0][i];s=s*u+trigcoef[1][i];}
    c=c+ball(1e-19);s=s*t+ball(1e-19);
    double e=(x-x.mid()).norm();
    auto widen=[&](B f,B df){
        return (f+ball(min(e,inc(e*inc(df.norm()+e*.5))))).clip(ball(1));};
    V z{widen(c,s),widen(s,c)};
    for(int j=(k%4+4)%4;j>0;--j)z=z.turn();
    return z;
}
// Power series in x^2. Horner simultaneously differentiated in w=x^2.
// |x|<=3 (sinc, degree 15 in w, bound using the 33! term),
// |x|<=1/2 (atan(x)/x and asin(x)/x, geometric majorant).
template<int order> Derivs special(B x,Special kind){
    B w=square(x);
    int m; double tail;
    if(kind==SINC){CHECK(x.norm()<=3);m=15;tail=1e-16;}
    else if(x.norm()<=.1){m=11;tail=1e-16;}
    else if(x.norm()<=.25){m=18;tail=1e-16;}
    else{CHECK(x.norm()<=.5);m=36;tail=1e-16;}
    B f=coeffs[kind][m],d=0,h=0;
    for(int i=m-1;i>=0;--i){
        if constexpr(order==2)h=h*w+2*d;
        if constexpr(order>=1)d=d*w+f;
        f=f*w+coeffs[kind][i];
    }
    B r=ball(tail);
    return {f+r,2*x*d+r,4*w*h+2*d+r};
}
template<int N> struct J {
    static constexpr int order=N==2?2:(N>0?1:0);
    B f;
    array<B,N> g{};
    array<B,N==2?3:0> h{};
    J(B a=B()):f(a){}
    J(double a):f(a){}
    static J var(B x,int i){J r(x);r.g[i]=1;return r;}
    friend J operator-(const J& a){
        J z(-a.f);
        for(int i=0;i<N;i++)z.g[i]=-a.g[i];
        if constexpr(N==2)for(int i=0;i<3;i++)z.h[i]=-a.h[i];
        return z;
    }
    friend J operator+(const J& a,const J& c){
        J z(a.f+c.f);
        for(int i=0;i<N;i++)z.g[i]=a.g[i]+c.g[i];
        if constexpr(N==2)for(int i=0;i<3;i++)z.h[i]=a.h[i]+c.h[i];
        return z;
    }
    friend J operator-(const J& a,const J& c){return a+(-c);}
    friend J operator*(const J& a,const J& c){
        J z(a.f*c.f);
        for(int i=0;i<N;i++)z.g[i]=a.g[i]*c.f+c.g[i]*a.f;
        if constexpr(N==2)for(int i=0;i<2;i++)for(int j=i;j<2;j++)
            z.h[i+j]=a.h[i+j]*c.f+c.h[i+j]*a.f+a.g[i]*c.g[j]+a.g[j]*c.g[i];
        return z;
    }
    friend J lift(const J& x,Derivs v){
        J z(v.f);
        for(int i=0;i<N;i++)z.g[i]=v.d*x.g[i];
        if constexpr(N==2)for(int i=0;i<2;i++)for(int j=i;j<2;j++)
            z.h[i+j]=v.d*x.h[i+j]+v.h*x.g[i]*x.g[j];
        return z;
    }
    friend J operator/(const J& a,const J& c){
        B r=recip(c.f),t=square(r);
        return a*lift(c,{r,-t,2*t*r});
    }
    friend J sq(const J& a){return lift(a,{square(a.f),2*a.f,2});}
    friend J rt(const J& a){
        CHECK(a.f.l>0); B r=root(a.f);
        return lift(a,{r,.5/r,-.25/(r*a.f)});
    }
    friend J sinj(const J& a){V z=cs(a.f);return lift(a,{z.y,z.x,-z.y});}
    friend J cosj(const J& a){V z=cs(a.f);return lift(a,{z.x,-z.y,-z.x});}
    friend J sc(const J& a){
        if(a.f.norm()<=3)return lift(a,special<order>(a.f,SINC));
        if(a.f.l>1||a.f.r< -1)return sinj(a)/a;
        return lift(a,{ball(1),ball(.5),ball(.334)});
    }
    friend J ac(const J& a){return lift(a,special<order>(a.f,ATANC));}
    friend J ar(const J& a){return lift(a,special<order>(a.f,ASINC));}
};
