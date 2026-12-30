#pragma once
#include "jet.h"
#include "../prices.h"
#ifdef CHECK_SEVEN
constexpr bool seven=true;
#else
constexpr bool seven=false;
#endif
using Row=array<I,7>;
Row table[31];
void init(){
    for(int k=0;k<31;k++)for(int i=0;i<7;i++)table[k][i]=q(data4[i][k],1000000);
    I w=table[18][0]+table[18][1]+table[18][2];
    I h=rt(q(3,4))*w+48*rt(2)*rt(q(9,10))*q(15,100)/25;
    for(int k=-1;k<=1;k++)table[6+k][3]=h+k*q(228049,1000000);
    if(seven){
        for(int k=0;k<=30;k++){
            table[k][5]=mx(7*table[k][3]/6,q(7*min(k,5),40));
        }
    }
}
Row interp(Z x){
    assert(x>=3*K/4&&x<=3*K/2);
    Z v=40*x-30*K;
    int i=min(int(v/K),29);
    I d=point(v-i*K);
    Row s;
    for(int j=0;j<7;j++)s[j]=table[i][j]+(table[i+1][j]-table[i][j])*d;
    return s;
}
using Four=array<I,4>;
I cap(I x,int m,int t){
    I u=q(t,1000);
    return mx(-m*u,mn(u,x));
}
Four prices(const Row &h,I t){
    I a=t-pi/2,b=t-2*pi/5;
    return {h[4]*(2*pi/3-t),h[0]*a+h[1]*cap(a,3,12)+h[2]*cap(a,3,45),
        h[3]*(t-pi/3),seven ? h[5]*(t-2*pi/7) : h[5]*b+h[6]*cap(b,4,28)};
}
struct Plane{
    Z v;array<Z,6> g;
    void add(const Plane& y){
        v+=y.v;for(int j=0;j<6;j++)g[j]+=y.g[j];
    }
    Z low(){Z d=v;for(Z z:g)d-=abs(z);return d;}
};
Plane affine(const J& y){
    Plane a;
    a.v=y.v.a-y.e;
    for(int k=0;k<6;k++){
        I t=y.g[k];Z z=a.g[k]=t.mid();
        a.v-=max(t.b-z,z-t.a);
    }
    return a;
}
using Planes=array<Plane,4>;
I secant(Z x,Z y,Z d,Z k){
    if(d<1000000)return 0;
    W t=W(y-x)*K/d;
    return point(Z(min(W(k),max(-W(k),t))));
}
bool edge(const J& X,const J& T,Planes &p){
    // Linear lower supports by checking residuals at the corners of every bilinear cell.
    Z u=max(3*K/4,X.lo()),v=min(3*K/2,X.hi());
    Z a=max(Z(0),T.lo()),b=min(pi.b,T.hi());
    if(a>b||u>v)return false;
    Z x=I(u,v).mid(),t=I(a,b).mid();
    Row left=interp(u),right=interp(v),mid=interp(x);
    Four L=prices(left,point(t)),R=prices(right,point(t)),P=prices(mid,point(a)),Q=prices(mid,point(b));
    Four dx,dt;Z low[4];
    for(int i=0;i<4;i++){
        dx[i]=secant(L[i].mid(),R[i].mid(),v-u,64*K);
        dt[i]=secant(P[i].mid(),Q[i].mid(),b-a,8*K);
        low[i]=1000*K;
    }
    I ts[8]={point(a),point(b)};int n=2;
    const I cuts[]={pi/2-q(36,1000),pi/2+q(12,1000),pi/2-q(135,1000),pi/2+q(45,1000),
        2*pi/5-q(112,1000),2*pi/5+q(28,1000)};
    for(I r:cuts)if(r.b>=a&&r.a<=b)ts[n++]=r;
    auto test=[&](Z y,const Row &h){
        for(int j=0;j<n;j++){
            auto cost=prices(h,ts[j]);
            for(int i=0;i<4;i++)low[i]=min(low[i],(cost[i]-dx[i]*(point(y)-X.v)-dt[i]*(ts[j]-T.v)).a);
        }
    };
    test(u,left);test(v,right);
    for(int i=0;i<=30;i++){
        Z y=(i+30)*(K/40);
        if(y>u&&y<v)test(y,table[i]);
    }
    for(int i=0;i<4;i++){
        J z=dx[i]*X+dt[i]*T;
        z.v=point(low[i]);
        p[i]=affine(z);
    }
    return true;
}
void vertices(const Plane &a,Z *v){
    v[0]=a.v;
    for(int j=0;j<6;j++){
        int m=1<<j;
        for(int i=0;i<m;i++){Z x=v[i];v[m+i]=x+a.g[j];v[i]=x-a.g[j];}
    }
}
Z difference(const Plane& a,const Plane& b){
    Z v=a.v-b.v;for(int j=0;j<6;j++)v-=abs(a.g[j]-b.g[j]);return v;
}
struct Bundle {
    Plane base;
    Planes p[6];
    bool bound(const J &H){
        // Use the central labelling only to choose two nonnegative multipliers.
        Plane tmp=base;
        Z loss[6];int choice[6];
        array<int,6> order{0,1,2,3,4,5};
        for(int i=0;i<6;i++){
            int z=p[i][0].v<=p[i][1].v?0:1;
            if(p[i][z].v>p[i][2].v)z=2;
            choice[i]=z;
            loss[i]=p[i][z].v-p[i][3].v;
        }
        sort(order.begin(),order.end(),[&](int i,int j){return loss[i]>loss[j];});
        for(int i=0;i<(seven ? 6 : 4);i++)if(loss[order[i]]>0)choice[order[i]]=3;
        for(int i=0;i<6;i++)tmp.add(p[i][choice[i]]);
        Z k=H.g[1].mid();
        I m=0;
        if(k>0&&H.v.a<=k&&tmp.g[1]>0)m=point(Z(min(W(40)*K,W(tmp.g[1])*K/k)));
        base.add(affine((-m)*H));
        Z lambda=seven ? 0 : max(Z(0),(loss[order[3]]+loss[order[4]])/2);
        Plane u=base;u.v-=4*lambda;
        for(int i=0;i<6;i++){
            int z=choice[i];Z offset=1000*K;
            for(int j=0;j<4;j++)offset=min(offset,difference(p[i][j],p[i][z])+(j==3?lambda:0));
            u.add(p[i][z]);u.v+=offset;
        }
        if(u.low()>0)return true;
        // Minimum of the affordable affine forms at all 64 corners.
        Z total[64],s1[64],s2[64],v[4][64];
        vertices(base,total);
        fill(s1,s1+64,1000*K);fill(s2,s2+64,1000*K);
        for(int i=0;i<6;i++){
            for(int j=0;j<4;j++)vertices(p[i][j],v[j]);
            for(int h=0;h<64;h++){
                Z d=min({v[0][h],v[1][h],v[2][h]});
                Z e=max(Z(0),d-v[3][h]);
                if(e<s1[h]){s2[h]=s1[h];s1[h]=e;}else s2[h]=min(s2[h],e);
                total[h]+=d-e;
            }
        }
        for(int h=0;h<64;h++)if(total[h]+(seven ? 0 : s1[h]+s2[h])<=0)return false;
        return true;
    }
};
