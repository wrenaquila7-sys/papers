#pragma once
#include "poly.h"
#include "../../stage1/prices.h"
namespace mix {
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
void startup(){
    setupAngles();
    for(auto&a:coef)for(auto&b:a)for(auto&c:b){
        long long z;assert(scanf("%lld",&z)==1&&abs(z)<=1200000000);c=z;
    }
    for(int i=0;i<64;i++)marks[i].make(i);
}
struct Wedge{
    J T[6],t[6],y;
    J X[6],U[6],x2[6],xy[3],h[6][3],h2[6][3];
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
};
}
