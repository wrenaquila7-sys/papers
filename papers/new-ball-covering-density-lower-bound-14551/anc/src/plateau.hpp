#pragma once
#include "corners.hpp"
namespace Proof37{
// Low-dimensional interpolation over all-II flag boxes.
// The radial reciprocal 1/(sqrt(s) r r') is jointly convex.
Z sinlo(Z a){
   assert(a>0&&a<=90*Q);
   Z t=fm(part(PI,180).l,a);
   assert(t>0&&t<2*Q);
   I z=sq(one(t));
   I y=1-z*part(1-z*part(1-z*part(1-z*part(1-part(z,110),72),42),20),6);
   return fm(t,y.l);
}
struct FlatRate{
 const Side&t;
 Z knot[NS]{};
 Z inv[32]{};
 Z cost[2]{};
 Z error=0;
 FlatRate(const Side&v):t(v){}
 void check(Z a){
   Z x=min(a,180*Q-a);
   if(!x)return;
   if(x<Q/100000){
     for(int j=t.span.l;j<=t.span.r+1;j++)for(int g=0;g<3;g++)
        knot[j]=max(knot[j],cm(pmax[j][g],Q+Q/1000000));
     return;
   }
   Z z=sinlo(x);assert(z>0);
   for(int j=t.span.l;j<=t.span.r+1;j++){
     for(int g=0;g<3;g++){
        Z y=upAt(j,15+g,a);
        for(int id=0;id<activeCount[j][g];id++){
          int u=activeTerms[j][g][id];
          Z v=min(x,t.profile.mmax[u]);
          y+=ceilq(W(bp[j][g][u])*v,2*Q*tab.h[u]);
        }
        knot[j]=max(knot[j],ceilq(W(y)*Q,z));
     }
   }
 }
 bool init(const Box&b,int i){
   if(!t.span.valid)return true;
   if(t.s.l<low||t.s.r>high)return false;
   check(t.ang.l);check(t.ang.r);
   for(int k=cell[t.ang.l>>prec]+1;theta[k]<t.ang.r;k++)check(theta[k]);
   Z list[2*NF+1];int count=0;
   for(int u=0;u<tab.nf;u++)for(Z a:{t.profile.mmax[u],180*Q-t.profile.mmax[u]})
      if(t.ang.l<a&&a<t.ang.r)list[count++]=a;
   if(t.ang.l<90*Q&&90*Q<t.ang.r)list[count++]=90*Q;
   sort(list,list+count);
   for(int j=0;j<count;j++)if(!j||list[j]!=list[j-1])check(list[j]);
   int j=t.span.l;
   if(t.s.r<=low+(j+1)*step){
      cost[0]=interpolate(knot[j],knot[j+1],t.span.wl);
      cost[1]=interpolate(knot[j],knot[j+1],64*(max(t.s.r,low)-low-j*step));
   }else{
      cost[0]=cost[1]=t.span.upper([&](int k){return knot[k];});
   }
   if(!cost[0]&&!cost[1])return true;
   auto h=adj[i];
   for(int c=0;c<2;c++){
      Z s=c?b.r[i]:b.l[i];I v[2][4];
      for(int w=0;w<2;w++)for(int k=0;k<4;k++){
        int l=h[2*w],r=h[2*w+1];
        I x=one((k&1)?b.r[l]:b.l[l]),y=one((k&2)?b.r[r]:b.l[r]);
        I u=part(x+y,2)-part(one(s),4)-sq(x-y)/(4*one(s));
        if(u.l<=Q/256)return false;
        v[w][k]=root(u);
      }
      for(int k=0;k<16;k++){
         I q=1/(root(one(s))*v[0][k%4]*v[1][k/4]);
         inv[k+16*c]=q.r;
         // We use the corner values rounded upward, including in covariance.
      }
   }
   Z gap=cost[1]-cost[0];
   for(int k=0;k<16;k++){
      Z e=ceilq(-W(gap)*(inv[k+16]-inv[k]),4*Q);
      error=max(error,e);
   }
   return true;
 }
 Z at(int i,int k)const{
   int c=k>>i&1;
   if(!cost[c])return 0;
   int j=16*c;
   for(int m=0;m<4;m++)j|=(k>>adj[i][m]&1)<<m;
   return cm(cost[c],inv[j]);
 }
};
struct FineTangent : Tangent{
 bool init(const Box&b){
  Vec s;for(int i=0;i<6;i++)s[i]=one(b.x[i]);
  I D;
  for(int j=0;;j++){
   D=volume2(s);
   if(D.l>=Q/32768&&(4*s[0]*s[2]-sq(s[0]+s[2]-s[5])).l>0)break;
   if(j==10)return false;
   int den=1<<(10-j);
   for(int i=0;i<6;i++)s[i]=one((b.x[i]*(den-1)+Q)/den);
  }
  I v=root(D),G=0,H=0;
#if P03_FAST
  Vec lengths;
  for(int i=0;i<6;i++)lengths[i]=root(s[i]);
#endif
  g.fill(0);
  for(const auto &m:inc){
   I z=root(s[m[0]]*s[m[1]]*s[m[2]]);
   Vec u{};
   for(int i:m)u[i]=z/(2*s[i]);
   for(int j=0;j<3;j++){
    int i=m[j],k=m[(j+1)%3],l=m[(j+2)%3];
#if P03_FAST
    I r=lengths[i];
#else
    I r=root(s[i]);
#endif
    I a=s[k]+s[l]-s[i^1],b=part(r,2);
    z=z+a*b;u[i]=u[i]+a/(4*r);u[i^1]=u[i^1]-b;u[k]=u[k]+b;u[l]=u[l]+b;
   }
   if(z.l<Q/8)return false;
   I f=2*at2(v,z)/v,h=inv(D+sq(z));
   G=G+f;
   H=H+(z*h-part(f,2))/D;
   for(int j=0;j<6;j++)g[j]=g[j]-2*h*u[j];
  }
  d=G;
  for(int j=0;j<6;j++){
   Vec a=s;a[j]=a[j]+1;
   g[j]=g[j]+H*(volume2(a)-D+part(s[j^1],4));
   d=d-g[j]*s[j];
  }
  return true;
 }
};
bool plateau(const Box&b,const Plane&p,const Cost&c,const Rates&r,const Tangent&t,Z G){
 FlatRate a[6]={r.side[0],r.side[1],r.side[2],r.side[3],r.side[4],r.side[5]};
 Z z=t.d.l-gb.r;
 for(int i=0;i<6;i++){
    if(!a[i].init(b,i))return false;
    z-=a[i].error;
 }
 Lift y,v;bool ok=true,plain=true;
 for(int k=0;k<64;k++){
   Z u=z,w=z-t.d.l+G,h=p.d;
   for(int i=0;i<6;i++){
      Z x=(k>>i&1)?b.r[i]:b.l[i];
      h+=fm(p.w[i],x);
      Z q=a[i].at(i,k);u+=fm(t.g[i].l,x)-q;w-=q;
   }
   ok=ok&&y.add(u,h);plain=plain&&v.add(w,h);
   if(!ok&&!plain)return false;
 }
 return true;
}
}
