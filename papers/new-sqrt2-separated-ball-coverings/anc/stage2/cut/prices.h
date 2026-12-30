#pragma once
#include "poly.h"
#include "../../stage1/prices.h"
namespace mix {
constexpr Z unit=K/(1<<21);
constexpr int blocked=1000000000;
constexpr int goal=(K/unit)/10000;
using Costs=array<int,cornerCount>;
using Matrix=array<Costs,16>;
using Values=array<Z,cornerCount>;
const I db=frac(5,24)*rt(pt(5*K))*ipi;
const I mu=db*(frac(5,12)+divpos(pt(25*K),pt(4*K)*ipi)*(pt(K)-divpos(pt(2*K),rt(pt(3*K)))));
const I om=divpos(rt(pt(27*K)),pt(4*K)*mu);
constexpr int type[4][4]={{0,1,1,2},{1,3,4,5},{1,4,3,5},{2,5,5,6}};
constexpr int adj[6][4]={{2,5,4,3},{2,4,5,3},{0,5,4,1},{0,4,5,1},{0,3,2,1},{0,2,3,1}};
constexpr int scale=100000000;
struct Mark{
    int link,n;
    int row[6],contrast[6][3];
    void make(int mask){
        auto f=[&](int i){return mask>>i&1;};
        link=4*(f(2)+2*f(5))+f(4)+2*f(3);
        n=popcount(unsigned(mask));
        for(int i=0;i<6;i++){
            auto [a,b,c,d]=adj[i];
            int A=f(a),B=f(b),C=f(c),D0=f(d);
            row[i]=2*type[3-A-2*B][3-C-2*D0]+f(i^1);
            contrast[i][0]=A-B+C-D0;
            contrast[i][1]=A+B-C-D0;
            contrast[i][2]=A-B-C+D0;
        }
    }
} marks[64];
Z coef[3][14][15];
I knots[2][31]; // w4, 7/6 w3
Z knot(int i){return flo(W(30+i)*K,40);}
void startup(){
    setupAngles();
    for(auto&a:coef)for(auto&b:a)for(auto&c:b){
        long long z;assert(scanf("%lld",&z)==1&&abs(z)<=1200000000);c=z;
    }
    for(int i=0;i<64;i++)marks[i].make(i);
    for(int j=0;j<=30;j++){
        knots[0][j]=frac(data4[4][j],1000000);
        I w=frac(data4[3][j],1000000);
        if(j>=5&&j<=7)w=rt(frac(3,4))*frac(304853,1000000)+frac(48,25)*rt(pt(2*K))*rt(frac(9,10))*frac(15,100)+frac((j-6)*228049,1000000);
        knots[1][j]=frac(7,6)*w;
    }
}
I tab(int j,Z x){
    // x is an exact fixed point. Truncating 40*x selects the true interval.
    assert(x>=3*K/4&&x<=3*K/2);
    Z l=40*x-30*K;
    int i=min(29,int(l/K));
    return knots[j][i]+pt(l-i*K)*(knots[j][i+1]-knots[j][i]);
}
I ramp(Z x){return imin(frac(83,100),pt(7*(x-3*K/4)));}
I weight(int j,Z x){return j?imax(tab(1,x),ramp(x)):tab(0,x);}
// Piecewise linear weight with a bounded residual from one chosen slope.
// Only the feasible part of X is used.
J charge(int j,const J& X,const J& t){
    I s=X.span();
    Z a=max(s.l,3*K/4),b=min(s.h,3*K/2);assert(a<=b);
    I w=weight(j,a),v=weight(j,b);
    Z m=(a==b)?0:clamp(rat(v.l-w.l,b-a),-16*K,16*K);
    Z center=X.v();
    auto diff=[&](Z x){return pt(m)*pt(x-center);};
    I l=tab(j,a)-diff(a),r=ramp(a)-diff(a);
    I d=w-diff(a);
    auto take=[&](Z y){
        I h=tab(j,y)-diff(y);
        if(j){
            I u=ramp(y)-diff(y);
            d=hull(d,imax(hull(l,h),hull(r,u)));
            r=u;
        }else d=hull(d,h);
        l=h;
    };
    // Split at the floor of each knot. On the first unit after a split
    // the change of slope can cost < 100 units relative to interpolation.
    int j0=max(1,int(40*a/K)-29);
    int j1=min(29,int(40*b/K)-30);
    Z cap=3*K/4+rat(83,700);
    auto split=[&](Z y){if(a<y&&y<b)take(y);};
    for(int k=j0;k<=j1;k++){
        if(j&&k==5)split(cap);
        split(knot(k));
    }
    if(j&&(j0>5||j1<5))split(cap);
    take(b);
    d=d+pad(100);
    Z v0=d.l+(d.h-d.l)/2;
    J p=X;p.c[0]=0;
    J g=(J(v0)+pt(m)*p)*t;
    I extra=(d-pt(v0))*t.span();
    g.e+=extra.norm();
    return g;
}
// Supply an affine lower bound in the three angular variables.
// Retain all mixed terms involving a height.
Values linearize(const J& v){
    auto isAngle=[](int k){return k==0||k==1||k==3;};
    Z zero=v.v()-v.e;
    for(int i=0;i<D;i++){
        Z a=v.c[quad(i,i)];
        if(isAngle(i)){
            for(int j:{0,1,3})if(j!=i)a-=(abs(v.c[quad(max(i,j),min(i,j))])+1)/2;
        }
        zero+=min(Z(0),a);
    }
    Values w{};
    w[0]=zero;
    for(int i=0;i<D;i++){
        int z=1<<i;
        for(int j=0;j<z;j++){
            Z u=v.c[1+i];
            for(int k=0;k<i;k++)if(!isAngle(i)||!isAngle(k))
                u+=(j>>k&1)?v.c[quad(i,k)]:-v.c[quad(i,k)];
            w[j+z]=w[j]+u;w[j]-=u;
        }
    }
    return w;
}
struct Wedge{
    J T[6],t[6],y;
    J X[6],U[6],x2[6],xy[3],h[6][3],h2[6][3],four[6],six[6];
    Values other[6];
    void features(){
        for(int i=0;i<6;i++){
            X[i]=8*(T[i]-J(K));U[i]=5*t[i]-J(2*PI)-J(I(0,2));
            x2[i]=sq(X[i]);
        }
        for(int j=0;j<3;j++)xy[j]=X[2*j]*X[2*j+1];
        for(int i=0;i<6;i++){
            auto [aa,bb,cc,dd]=adj[i];
            const J &a=X[aa],&b=X[bb],&c=X[cc],&d=X[dd];
            h[i][0]=pt(K/2)*(a-b+c-d);
            h[i][1]=pt(K/2)*(a+b-c-d);
            h[i][2]=pt(K/2)*(a-b-c+d);
            for(int j=0;j<3;j++)h2[i][j]=sq(h[i][j]);
        }
    }
    void nonfive(int i){
        four[i]=frac(43,100)*(J(halfpi)-t[i]);
        six[i]=frac(4,5)*(t[i]-J(fracpi(1,3)));
        other[i]=linearize(charge(1,T[i],t[i]-J(fracpi(2,7))));
        Z u=min(T[i].hi(),3*K/2);
        Z rho=isqrt(W(K-cei(2*u,3))*K);
        if(!rho||t[i].hi()>=4*anglePt(K,rho).l){
            Values w=linearize(charge(0,T[i],J(fracpi(2,3))-t[i]));
            for(int j=0;j<cornerCount;j++)other[i][j]=min(other[i][j],w[j]);
        }
    }
    J dot(int i,const Mark& M,int block)const{
        const Z *w=coef[block][M.row[i]];
        W v[L]={},e=0;
        v[0]=W(w[0])*K;
        auto add=[&](Z k,const J& t){
            if(!k)return;
            e+=W(abs(k))*t.e;
            for(int j=0;j<L;j++)v[j]+=W(k)*t.c[j];
        };
        add(w[1],X[i]);add(w[2],X[i^1]);add(w[3],U[i]);add(w[4],U[i^1]);
        add(3*w[5],y);add(w[9],x2[i]);add(w[10],x2[i^1]);add(w[11],xy[i/2]);
        for(int j=0;j<3;j++){
            add(w[6+j]*M.contrast[i][j],h[i][j]);add(w[12+j],h2[i][j]);
        }
        J r;
        for(int j=0;j<L;j++)r.c[j]=flo(v[j],scale);
        r.e=L+cei(e,scale);
        return r;
    }
    void lower(uint32_t flags,Matrix &out){
        for(auto&v:out)v.fill(blocked);
        features();
        int priced=0;
        for(uint32_t u=flags;u;u&=u-1){
            int m=2*countr_zero(u)+1;
            const Mark& M=marks[m];
            J v=y;
            if(M.n>1)v=v+(M.n-1)*dot(0,M,0);
            Values low{};
            for(int j=1;j<=5;j++){
                if(m>>j&1)v=v-dot(j,M,0);
                else{
                    if(!(priced>>j&1)){nonfive(j);priced|=1<<j;}
                    J r=dot(j,M,1)+six[j],s=dot(j,M,2)+four[j];
                    Values a=linearize(r),b=linearize(s);
                    for(int i=0;i<cornerCount;i++)low[i]+=min({a[i],b[i],other[j][i]});
                }
            }
            Values val=linearize(v);
            auto& r=out[M.link];
            for(int i=0;i<cornerCount;i++){
                Z k=flo(val[i]+low[i],unit*M.n);
                assert(abs(k)<100*(K/unit));
                r[i]=min(r[i],int(k));
            }
        }
    }
};
}
