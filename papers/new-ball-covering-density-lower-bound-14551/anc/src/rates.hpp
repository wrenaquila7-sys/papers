#pragma once
#include "read.hpp"
#include "arc38.h"
namespace Proof37 {
using namespace Mix37;
using Table37::NS;
using Table37::NF;
using Table37::NT;
using Table37::NA;
Table37::Data tab;
constexpr Z step=Q/64,low=48*step,high=84*step;
#include "profile.hpp"
constexpr int ratecode=436;
Z f[NS][18][NA],theta[NA],bp[NS][3][NF];
int cell[181];
Z pmax[NS][3]; // global II angular Lipschitz at both endpoint zeros, per radian
Z maxcoeff;
int activeCount[NS][3]{}, activeTerms[NS][3][NF]{};
void initrates(const char*name,int error){
 setup();gb=gb-rat(error,1000000);tab.read(name);
 for(int j=0;j<tab.na;j++){
   theta[j]=tab.a[j]*Q;
   for(int k=tab.a[j];k<=180;k++)cell[k]=min(j,tab.na-2);
 }
 for(int i=0;i<NS;i++){
   for(int t=0;t<18;t++)for(int j=0;j<tab.na;j++)f[i][t][j]=tab.t[i][t][j]*stationFactor[i];
   for(int k=0;k<3;k++){
      Z w=0;
      for(int j=1;j+1<tab.na;j++)
         w=max(w,ceilq(f[i][k+15][j],min(tab.a[j],180-tab.a[j])));
      for(int l=0;l<tab.nf;l++){
         bp[i][k][l]=tab.p[i][k][l]*stationFactor[i];
         if(bp[i][k][l])activeTerms[i][k][activeCount[i][k]++]=l;
         w+=ceilq(bp[i][k][l],2*tab.h[l]);
      }
      pmax[i][k]=ceilq(W(180)*Q*w,PI.l);
      maxcoeff=max(maxcoeff,pmax[i][k]);
   }
 }
 assert(maxcoeff<Q/2);
 for(int i=0;i<6;i++)for(int j=0;j<4;j++){
   int v=j<2?::a[i^1] : ::b[i^1];
   int p=j%2?::b[i] : ::a[i];
   adj[i][j]=idx[v][p];fidx[i][j/2]=j<2?::b[i^1]: ::a[i^1];
 }
}
int seg(Z s){return clamp(int((s-low)/step),0,NS-2);}
I deg(I x){I u=(180*x)/PI;return {max(Z(0),u.l),min(180*Q,u.r)};}
Z interpolate(Z a,Z b,Z t){
 assert(t>=0&&t<=Q);return a+cm(b-a,t);
}
Z upAt(int v,int k,Z a){
 int b=cell[a>>prec];Z l=theta[b];
#if P03_FAST
 // ceil(ceil(x)/d) = ceil(x/d) for positive integer d, even if x is negative.
 Z d=tab.a[b+1]-tab.a[b];
 Z u=cm(f[v][k][b+1]-f[v][k][b],a-l);
 return f[v][k][b]+u/d+(u%d>0);
#else
 return f[v][k][b]+ceilq(W(f[v][k][b+1]-f[v][k][b])*(a-l),theta[b+1]-l);
#endif
}
Z above(int v,int k,I a){
 Z y=max(upAt(v,k,a.l),upAt(v,k,a.r));
 for(int i=cell[a.l>>prec]+1;theta[i]<a.r;i++)y=max(y,f[v][k][i]);
 return y;
}
struct Span{
 int l,r;
 Z wl,wr;
 bool valid=false;
 void init(I s){
   if(s.l>=high||s.r<=low)return;
   valid=true;
   l=seg(s.l);r=seg(s.r);
   wl=64*(max(s.l,low)-low-l*step);
   wr=64*(min(s.r,high)-low-r*step);
   assert(wl>=0&&wl<=Q&&wr>=0&&wr<=Q);
 }
 template<class F> Z upper(F fn)const{
   if(!valid)return 0;
   Z a=fn(l),b=fn(l+1);
   if(l==r)return interpolate(a,b,a>b?wl:wr);
   Z best=max(interpolate(a,b,wl),b);
   for(int i=l+2;i<=r;i++)b=fn(i),best=max(best,b);
   return max(best,interpolate(b,fn(r+1),wr));
 }
};
I phase(I x,I y,I s){
#if P03_FAST
 static TripleMemo<I> memo;
 return memo.obtain(x,y,s,[&]()->I{
#endif
 I n=x+y-s,prod=4*x*y;
 I z=part(3*(prod-sq(n)),2)-s*prod;
 if(z.r<0)return {0,180*Q};
 if(s.r-s.l<=Q/8){
   I w{};bool have=false;
   for(auto a:{lo(x),hi(x)})for(auto b:{lo(y),hi(y)})for(auto c:{lo(s),hi(s)}){
      I t=(6-4*c)*a*b-part(3*sq(a+b-c),2);
      w=have?unite(w,t):t;have=true;
   }
   for(auto a:{x,y,s})w.r+=(3*cm(a.r-a.l,a.r-a.l)+7)/8;
   z=in(z,w);
   if(z.r<0)return {0,180*Q};
 }
 return deg(at2(root(positive(z)),n*root(s)));
#if P03_FAST
 });
#endif
}
struct Profile{
 I ph[2];
 Z extra[3][NF]{},mmax[NF]{};
 bool active=false;
 void init(const Box&b,int i,I s,I a){
   if(s.r<=50*step||s.l>=72*step)return;
   active=true;
   for(int d=0;d<2;d++){
      int u=adj[i][2*d],v=adj[i][2*d+1];
      ph[d]=phase(I(b.l[u],b.r[u]),I(b.l[v],b.r[v]),s);
   }
   for(int u=0;u<tab.nf;u++){
     Z h=tab.h[u]*Q,r=tab.r[u]*Q,Y=0;
     for(int d=0;d<2;d++){
       Z lo=clamp(min(ph[d].l-r,70*Q-ph[d].r),Z(0),h);
       Z hi=clamp(min(ph[d].r-r,70*Q-ph[d].l),Z(0),h);
       extra[d][u]=ceilq(h-lo,2*tab.h[u]);Y+=hi;
     }
     mmax[u]=Y;
     extra[2][u]=ceilq(min({a.r,180*Q-a.l,Y}),2*tab.h[u]);
   }
 }
 Z charge(int j,int k,int dir)const{
   if(!active||j<3||j>23)return 0;
   Z v=0;for(int a=0;a<activeCount[j][k];a++){
     int u=activeTerms[j][k][a];v+=cm(extra[dir][u],bp[j][k][u]);
   }
   return v;
 }
};
constexpr Z dead=-5000*Q;
Z perVol(Z x,I v){
 if(x==0)return 0;
 if(x<0)return ceilq(W(x)*Q,v.r);
 return v.l?capped(W(x)*Q,v.l):inf;
}
#if P03_ENGINE >= 2
// Piecewise-linear base II tariff, with zero endpoints. On a knot
// cell min(a,180-a) is concave. Use only knots bracketing this box;
// a channel with zero certified maximum is exactly free.
Z iiSlope(int j,int k,I angle,const Profile&p) {
    int first=cell[angle.l>>prec],last=cell[angle.r>>prec]+1;
    assert(0<=first&&first<last&&last<tab.na);
    Z w=0;
    for(int l=max(1,first);l<=min(last,tab.na-2);l++)
        w=max(w,ceilq(f[j][k+15][l],min(tab.a[l],180-tab.a[l])));
    for(int i=0;i<activeCount[j][k];i++){
        int l=activeTerms[j][k][i];
        if(p.active&&p.mmax[l]>0)w+=ceilq(bp[j][k][l],2*tab.h[l]);
    }
    Z m=ceilq(W(180)*Q*w,PI.l);
    assert(0<=m&&m<=pmax[j][k]);
    return m;
}
#endif
struct Side{
 Span span;
 I ang,s,vol;
 Profile profile;
 Z charge[4][18]{};
 Z sup[4]{};
 // d=0,1 AI, d gives the I wing. d=2 II. d=3 AA.
 void init(const Box&b,const Cost&c,int i,unsigned opts,Z vmin){
   s=I(b.l[i],b.r[i]);span.init(s);if(!span.valid)return;
   I rs=root(s);
   ang=deg(at2(2*rs*c.V,c.N[i]));
   if(opts&7)profile.init(b,i,s,ang);
   vol=c.V;
   Z lim=0;
   if(opts&4){
     Z z=radial(b,i);assert(z>0);
     lim=ceilq(W(PI.r)*Q,2*z);
     Z u=max(c.N[i].l,-c.N[i].r);
     if(u>Q/128)lim=min(lim,ceilq(W(2)*Q*rs.r,u));
   }
   for(int d=0;d<4;d++){
     if(!(opts>>d&1))continue;
     int start=(d==3?0:(d==2?15:9)),end=d==3?9:(d==2?18:15);
     I v=vol;
     if(d!=2)v.l=max(v.l,vmin);
     sup[d]=dead;
     for(int t=start;t<end;t++){
        int k=t%3;
        Z y=span.upper([&](int j){return above(j,t,ang)+(d==3?0:profile.charge(j,k,d));});
        Z q=perVol(y,v);
#if P03_ENGINE >= 2
        if(d==2)q=min(q,cm(lim,span.upper([&](int j){return iiSlope(j,k,ang,profile);})));
#else
        if(d==2)q=min(q,cm(lim,span.upper([&](int j){return pmax[j][k];})));
#endif
        charge[d][t]=q;sup[d]=max(sup[d],q);
     }
   }
 }
};
int flags(int m,int i){
 int a=(m>>fidx[i][0])&1,b=(m>>fidx[i][1])&1;
 return (a?b?3:1:b?0:2);
}
int letter(int b,int m,int i,int g){
 int t=0;
 for(int j=0;j<2;j++)if(m>>fidx[i][j]&1){
    int n=(b>>adj[i][2*j]&1)+(b>>adj[i][2*j+1]&1);
    t+=ratecode>>(3*g+n)&1;
 }
 int d=flags(m,i);
 return (d==3?0:d==2?15:9)+3*t+g;
}
struct Pattern{
 int modes[16][6]{};
 int tags[16][64][6][3]{};
 void init(){for(int m=0;m<16;m++)for(int i=0;i<6;i++){
    modes[m][i]=flags(m,i);
    for(int b=0;b<64;b++)for(int g=0;g<3;g++)tags[m][b][i][g]=letter(b,m,i,g);
 }}
};
Pattern pattern;
struct Rates{
 Side side[6];
 Z upper(int m,int k)const{
   if(k>=2)return side[1].sup[2];
   Z val=dead;
   if(!m){
      Z t=0;
      for(int i=0;i<6;i++)if(k==0||(i==0||i==2||i==5))t+=side[i].sup[2];
      return t;
   }
#if P03_FAST
   // An II edge belongs to no marked face. Its bit cannot enter the
   // tariff of another edge, so its three choices maximize independently.
   int bits=0;
   Z fixed=0;
   for(int i=0;i<6;i++)if(!k||i==0||i==2||i==5){
      if(pattern.modes[m][i]==2)fixed+=side[i].sup[2];
      else bits|=1<<i;
   }
   for(int b=bits;;b=(b-1)&bits){
      Z t=fixed;
      for(unsigned active=unsigned(bits);active;active&=active-1){
        int i=countr_zero(active);
        const auto*p=pattern.tags[m][b][i];
        const auto*c=side[i].charge[pattern.modes[m][i]];
        t+=(b>>i&1)?c[p[2]]:max(c[p[0]],c[p[1]]);
      }
      val=max(val,t);
      if(!b)break;
   }
#else
   int num=k==0?64:8;
   for(int q=0;q<num;q++){
     int b=k==0?q:(q&1)|((q&2)<<1)|((q&4)<<3);
     Z t=0;
     for(int i=0;i<6;i++){
        if(k==1&&i!=0&&i!=2&&i!=5)continue;
        const auto*p=pattern.tags[m][b][i];
        const auto*c=side[i].charge[pattern.modes[m][i]];
        t+=(b>>i&1)?c[p[2]]:max(c[p[0]],c[p[1]]);
     }
     val=max(val,t);
   }
#endif
   return val;
 }
};
}
