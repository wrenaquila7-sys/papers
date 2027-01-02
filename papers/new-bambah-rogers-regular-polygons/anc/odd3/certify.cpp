// Finite interval test for odd n divisible by 3. Build flags in replay.sh
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <ctime>
using namespace std;
using D=double;
#ifdef INTEGER
#include "dyadic.hpp"
#else
constexpr D tiny=0x1p-39;
struct I{
 D l,u;
 I(D x=0):l(x),u(x){}
 I(D a,D b):l(a),u(b){}
 D mid()const{return (l+u)*0.5;}
 D wid()const{return u-l;}
 D mag()const{return max(-l,u);}
};
I pad(D a,D b,D delta=tiny){
 assert(a>=-8192 && b<=8192 && a<=b);
 return {a-delta,b+delta};
}
I operator+(I a,I b){return pad(a.l+b.l,a.u+b.u);}
I operator-(I a){return I(-a.u,-a.l);}
I operator-(I a,I b){return a+(-b);}
I operator*(I a,I b){
 D l=a.l*b.l,u=a.l*b.u,x=a.u*b.l,y=a.u*b.u;
 return pad(min(min(l,u),min(x,y)),max(max(l,u),max(x,y)));
}
I operator/(I a,I b){assert(b.l>0);return a*pad(1/b.u,1/b.l);}
I sq(I a){
 if(a.l>0||a.u<0)return a*a;
 return {0,a.mag()*a.mag()+tiny};
}
I root(I a){assert(a.u>=0);return pad(sqrt(max(0.,a.l)),sqrt(a.u));}
I ratio(D a,D b){return pad(a/b,a/b);}
#endif
I hull(I a,I b){return {min(a.l,b.l),max(a.u,b.u)};}
I meet(I a,I b){I t(max(a.l,b.l),min(a.u,b.u));assert(t.l<=t.u);return t;}
const I pi=pad(3.14159265358979,3.14159265358980), h3=root(3)/2, b0=pi/3;
double k=1.75;
I gam;
// Taylor polynomials for normalized trig functions, |x| <= 2.2
// S(x)=(x-sin(x))/x^3; C(x)=(1-cos(x))/x^2
I S(I x){
 assert(x.mag()<=2.2);
 I z=sq(x);
 return ratio(1,6)-z*(ratio(1,120)-z*(ratio(1,5040)-z*(ratio(1,362880)-z*(ratio(1,39916800)-z*(ratio(1,6227020800.)-z*I(0,1.e-12))))));
}
I C(I x){
 assert(x.mag()<=2.2);
 I z=sq(x);
 return 0.5-z*(ratio(1,24)-z*(ratio(1,720)-z*(ratio(1,40320)-z*(ratio(1,3628800)-z*(ratio(1,479001600)-z*I(0,1.2e-11))))));
}
I sinc(I x){return 1-sq(x)*S(x);}
I sn(I x){return x*sinc(x);}
I cs(I x){return 1-sq(x)*C(x);}
// x = phase in units of pi/n
I phase(I t){
 if(t.wid()>=1)return {-.5,.5};
 int i=(int)floor(t.l),j=(int)floor(t.u);
 if(i==j)return (i%2==0)? t-I(i+.5):I(i+.5)-t;
 if(j%2==0)return meet(I(-.5,.5),pad(-.5,max(j-t.l,t.u-j)-.5));
 return meet(I(-.5,.5),pad(.5-max(j-t.l,t.u-j),.5));
}
I primitive(I t){
 I y=t.mid();
 int j=int(floor(y.l));
 I x=t-(j+.5);
 if(x.mag()>.5) {
    if(x.mag()>=1) return {-.125,.125};
    I v=phase(t); I f=sq(v)*.5-.125;
    return {-f.mag(),f.mag()};
 }
 I f=.5*sq(x)-.125;
 return j%2==0? f:-f;
}
I avgx(I t,I delta){
 I seg=hull(t,t+delta);
 if(floor(seg.l)==floor(seg.u))return phase(t+0.5*delta);
 I x=phase(t), y=phase(t+delta);
 D r=delta.mag()/2;
 return meet(phase(seg),meet(x+I(-r,r),y+I(-r,r)));
}
I HH(I x,I y,I c){
 I s=x+y;
 return s*(c/4-ratio(k,12)*(sq(s)-x*y));
}
struct Box{I t[3],h,a;};
long long nodes=0,fail=0,stop=20000000,counts[8]={};
int maxdepth=0;
void show(Box P,int depth,D val){
 printf("open %d %.9g ",depth,val);
 for(I x:{P.t[0],P.t[1],P.t[2],P.h,P.a})printf(" [%.10g,%.10g]",x.l,x.u);
 printf("\n");fflush(stdout);
}
void search(Box P,int depth){
 if(nodes>=stop||fail>=4)return;
 nodes++;maxdepth=max(maxdepth,depth);
 I *t=P.t,a=P.a, h=P.h,A=sq(a),d[3],u[3],Dlt=0;
 // Cyclically choose the smallest folded phase at the first vertex.
 if(phase(t[0]).l>min(phase(t[1]).u,phase(t[2]).u)){counts[0]++;return;}
 // angle beta of the edge is pi/3 + u/2
 for(int i=0;i<3;i++){
  d[i]=t[(i+1)%3]-t[i]; u[i]=a*d[i];
  if(u[i].l>=b0.u||u[i].u<=-2*b0.u){counts[0]++;return;}
  u[i]=meet(u[i],I(-2*b0.u,b0.u));
  I z=u[i];
  Dlt=Dlt+sq(d[i])*(C(z)*.5-z*S(z)/(4*h3));
 }
 // upper fit via triples of supporting lines
 int j[3];I z[3],w[3];
 for(int opts=0;opts<(a.u>.09&&h.u>.04?8:1);opts++){
 for(int i=0;i<3;i++){
   j[i]=2*int(floor(t[i].mid()/2))+1;
   if(opts&(1<<i))j[i]+= t[i].mid()>j[i]?2:-2;
   z[i]=t[i]-j[i];
 }
 bool ok=true;
 for(int i=0;i<3;i++){
  I angle=a*(j[(i+2)%3]-j[(i+1)%3]);
  if(angle.l<=-2*b0.l||angle.u>=b0.l){ok=false;break;}
  w[i]=h3*cs(angle)-sn(angle)*.5;
  if(w[i].l<=0||z[i].mag()>2){ok=false;break;}
 }
 if(ok){
  I num=0,den=0;
  for(int i=0;i<3;i++){
   I s=sq(z[i])*C(a*z[i]);
   num=num+w[i]*(s-.25*C(.5*a));
   den=den+w[i]*(1-A*s);
  }
  if(den.l>.01)h.u=min(h.u,(num/den).u);
 }
 if(h.l>h.u){counts[1]++;return;}
 }
 P.h=h;
 // local lemma
 if(h.l>=-.059&&max({(t[0]-.5).mag(),(t[1]-.5).mag(),(t[2]-.5).mag()})<=.039){counts[2]++;return;}
 I r=1+A*h;
 I ar=3*h+1.5*A*sq(h)-sq(r)*Dlt;
 if(h.u<=0 && ar.u< -(k==1.75?3.6:14.4)){counts[3]++;return;}
 if(a.l>.001 && (ar+3*(k/(16*a* h3)+.15)).u<0){counts[4]++;return;}
 I c=sinc(.5*a)/cs(.5*a);
 I cost=ar;
 bool smooth=true;
 I R[3];
 I gcoef=3, rest=1.5*A*sq(h)-sq(r)*Dlt;
 bool combine=true;

 for(int i=0;i<3;i++){
  int b=(i+1)%3;
  I g=.5*u[i],sm=sn(g),cm=cs(g);
  I s=meet(h3*cm+.5*sm,I(0,1)), co=meet(.5*cm-h3*sm,I(0,1));
  I r2c=sq(co)-A*h*(2+A*h)*sq(s);
  I v0=co+root(hull(r2c,0));
  // lower endpoint of sqrt should also be kept
  if(r2c.l>=0)v0=co+root(r2c);
  if(r2c.l<=0||v0.l<.01){smooth=false;combine=false;}
  if(r2c.u<=0&&a.l>.01) {
    I eta=(pi/6-g)/a;
    I add=(primitive(t[b]+eta)-primitive(t[i]-eta)-primitive(t[b])+primitive(t[i]))*gam/a;
    I corr=HH(phase(t[i]-eta),phase(t[b]+eta),c);
    cost=cost+add+corr; continue;
  }
  if(v0.l<.01){
   if(a.l<=.001){cost=I(1,1);break;}
   cost=cost+I(-1,1)*(k/(8*a*h3)+.15);
   continue;
  }
  I he=h;
  if(r2c.l<0){
    if(a.l>.01 && s.l>.5){
     I lim=sq(co)/(A*s*(1+s));
     he=I(min(lim.l,h.l),min(lim.u,h.u));
    } else he=hull(h,0);
  }
  I V=he*s/v0;
  I T=meet(A*V,I(-1,1)),T2=sq(T);
  I f=meet(1-T2*(ratio(1,3)-T2*(ratio(1,5)-I(0,.143)*T2)),I(.78,1));
  I q=2*V*f,eta=a*q;
  if(eta.mag()>4){ smooth=false;combine=false;
   if(a.l<=.001){cost=I(1,1);break;}
   cost=cost+I(-1,1)*(k/(8*a*h3)+.15);continue;
  }
  I av=avgx(t[i],-eta)+avgx(t[b],eta);
  I add=gam*q*av;
  R[i]=2*s*f/v0;
  gcoef=gcoef+gam*R[i]*av;
  if((t[i]-eta).l<0 || (t[i]-eta).u>1 || (t[b]+eta).l<0 || (t[b]+eta).u>1 || t[i].l<0||t[i].u>1)smooth=false;

  if(a.l>.001){
    add=meet(add,(primitive(t[b]+eta)-primitive(t[i]-eta)-primitive(t[b])+primitive(t[i]))*gam/a);
    D mx=(k/(8*a*h3)).u;
    add=meet(add,I(-mx,mx));
  }
  I corr=HH(phase(t[i]-eta),phase(t[b]+eta),c);
  cost=cost+add+meet(corr,I(-.15,.15));rest=rest+meet(corr,I(-.15,.15));
 }
 if(cost.u<0){counts[5]++;return;}
 if(combine&&(gcoef*h+rest).u<0){counts[6]++;return;}
 if(smooth){
   I W=0,V=0,rem=0,skew=0;
   for(int i=0;i<3;i++){
     I y=t[i]-.5,z=t[(i+1)%3]-.5,E=a*h*R[i];
     W=W+y; V=V+sq(y);
     rem=rem+(y+z)*(gam*h*(R[i]-2*h3)-ratio(k,12)*(d[i]*E+sq(E)));
     skew=skew+sq(y)*y*S(a*y);
   }
   I bd=V*.5-ratio(k,6)*c*sq(W)-sq(r)*Dlt+1.5*A*sq(h)+rem+(1+ratio(k,3)*W)*(c*.5*A*skew+3*A*sq(h)/r);
   if(bd.u<0){counts[7]++;return;}
 }
 I *split=t; D size=t->wid();
 for(int i=1;i<3;i++)if(t[i].wid()>size)split=t+i,size=t[i].wid();
 if(2*h.wid()>size)split=&P.h,size=2*h.wid();
 if(a.wid()>size)split=&P.a,size=a.wid();
 if(size<1.e-7 || depth>110){show(P,depth,cost.u);fail++;return;}
 D l=split->l,u1=split->u,md=split->mid();
 *split=I(l,md);search(P,depth+1);
 *split=I(md,u1);search(P,depth+1);
}
int main(int argc,char**argv){
 assert(argc>=2 && argc<=3);
 if(argc>=3)stop=atoll(argv[2]);
 int n=atoi(argv[1]);
 assert(n==9||n==-15);if(n==9)k=1.9375;
#ifdef CONTROL
 assert(n==9);k=1.75;
#endif
 gam=k/(4*h3);
 I a=n>0 ? pi/n : I(0,(pi/(-n)).u);
 assert(argc<=3);
 int m=10;
 for(int i=-m;i<=m;i++)for(int j=-m;j<=m;j++){
   if(abs(i-j)>m)continue;
   Box P={{I(0,1),I(i,i+1),I(j,j+1)},I(-3,.411),a};
   long long prev=nodes;
   if(n>0)search(P,0);else{ P.a=I(0,.06);search(P,0);P.a=I(.06,.125);search(P,0);P.a=I(.125,a.u);search(P,0);}
   if(nodes-prev>20000){printf("pair %d %d nodes %lld total %lld cpu %.2f\n",i,j,nodes-prev,nodes,double(clock())/CLOCKS_PER_SEC);fflush(stdout);}
   if(nodes>=stop||fail) {printf("ended at %d %d\n",i,j);goto done;}
 }
 done:
 printf("n=%d nodes=%lld fail=%lld depth=%d time=%.3g ",n,nodes,fail,maxdepth,double(clock())/CLOCKS_PER_SEC);
 for(auto v:counts)printf(" %lld",v);
 printf("\n");
 return fail||nodes>=stop;
}
