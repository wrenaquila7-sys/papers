#include "vibase.h"

namespace Area37 {
using V=array<Z,6>;
using A=array<Z,3>;
constexpr int inc[4][3]={{0,2,4},{0,3,5},{1,2,5},{1,3,4}};
constexpr Z P=3*(Z(1)<<15),P2=P*P;
I g0,keep,rebate;
Z ceilq(W a,W b){return -floorq(-a,b);}
struct Box{
 V l,r,x;
 Z totalLo,totalHi,width;
 void setup(){
  totalLo=totalHi=width=0;
  for(int i=0;i<6;i++){
   assert(Q/128<=l[i]&&l[i]<r[i]&&r[i]<=3*Q/2);
   x[i]=(l[i]+r[i])/2;
   totalLo+=l[i];totalHi+=r[i];width=max(width,r[i]-l[i]);
  }
 }
};
// For l_i^2=s_i, the squared determinant of the three edge vectors.
I volume2(const Vec&s){
 I a=s[2]+s[4]-s[1],b=s[0]+s[4]-s[3],c=s[0]+s[2]-s[5];
 return s[0]*s[2]*s[4]+part(a*b*c-s[0]*sq(a)-s[2]*sq(b)-s[4]*sq(c),4);
}
// A radius support d + <w,s> <= 0, valid for any real weights at the four vertices.
struct Plane{
 V w;
 Z d;
 Plane(const V&mid){
  double s[6];for(int i=0;i<6;i++)s[i]=double(mid[i])/Q;
  double x=s[2]+s[4]-s[1],y=s[0]+s[4]-s[3],z=s[0]+s[2]-s[5];
  double X=2*s[0],Y=2*s[2],Z0=2*s[4],t[4];
  t[1]=s[0]*(Y*Z0-x*x)+s[2]*(y*x-z*Z0)+s[4]*(z*x-Y*y);
  t[2]=s[0]*(y*x-z*Z0)+s[2]*(X*Z0-y*y)+s[4]*(z*y-X*x);
  t[3]=s[0]*(z*x-Y*y)+s[2]*(z*y-X*x)+s[4]*(X*Y-z*z);
  t[0]=X*Y*Z0+2*x*y*z-X*x*x-Y*y*y-Z0*z*z-t[1]-t[2]-t[3];
  double u=1.e-12;
  for(auto y:t)u=max(u,abs(y));
  Z h[4],sum=0;
  for(int i=0;i<4;i++){
   h[i]=llround(t[i]/u*65536);assert(abs(h[i])<=65536);
   sum+=h[i];
  }
  static_assert(prec==42);
  d=-3*sum*sum*(Q>>35);
  for(int i=0;i<6;i++)w[i]=h[::a[i]]*h[::b[i]]*(Q>>32);
 }
 Z lower(const Box&b)const{
  Z a=d;for(int i=0;i<6;i++)a+=fm(w[i],w[i]>0?b.l[i]:b.r[i]);
  return a;
 }
};
// G=sum_i solid_angle_i/sqrt(volume2).  It is convex in the six s_i.
// Compute the affine minorant at a nearby point in the open Gram cone.
struct Tangent{
 Vec g;
 I d;
 bool init(const Box&b){
  Vec s;for(int i=0;i<6;i++)s[i]=one(b.x[i]);
  I D;
  for(int j=0;;j++){
   D=volume2(s);
   if(D.l>=Q/512&&(4*s[0]*s[2]-sq(s[0]+s[2]-s[5])).l>0)break;
   if(j==12)return false;
   for(auto&a:s)a=one((a.l*15+Q)/16);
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
 Z lower(const Box&b,const Plane&plane)const{
  Z y=INT64_MIN;
  for(int j=-1;j<6;j++){
   Z eta=0;
   if(j>=0){
    if(!plane.w[j])continue;
    W e=-W(g[j].l)*Q/plane.w[j];
    if(e<=0||e>500*Q)continue;
    eta=cast(e);
   }
   Z z=d.l+fm(eta,plane.d);
   for(int i=0;i<6;i++){
    Z f=g[i].l+fm(eta,plane.w[i]);
    z+=fm(f,f>0?b.l[i]:b.r[i]);
   }
   y=max(y,z);
  }
  return y;
 }
};
// 0: impossible face. 1: continue. 2: all four projected caps are complete.
int faces(const Box&b){
 bool full=true;
 Vec s;for(int i=0;i<6;i++)s[i]=I(b.l[i],b.r[i]);
 for(const auto &m:inc){
  I h=0,prod=1,phi=0;Z err=0;
  for(int j=0;j<3;j++){
   int i=m[j]^1,k=m[(j+1)%3]^1,l=m[(j+2)%3]^1;
   h=h+one(b.x[i])*one(b.x[k]+b.x[l]-b.x[i]);
   err+=cm(magnitude(s[k]+s[l]-s[i]),2*(b.r[i]-b.x[i]));
   prod=prod*s[i];
   phi=phi+s[i]*s[i^1]*(s[k]+s[l]-s[i]);
  }
  h=h+I(-err,err);
  if(8*prod.l>3*h.r)return 0;
  if(4*prod.r>h.l||phi.l<=2*prod.r)full=false;
 }
 return full?2:1;
}
struct Point{
 A a;
 Z L,U;
 W bare;
 bool high;
};
Z det(const A&a,const A&b,const A&c){
 return abs((a[1]-c[1])*(b[2]-c[2])-(a[2]-c[2])*(b[1]-c[1]));
}
A mid(const A&a,const A&b){
 A x;
 for(int i=0;i<3;i++){assert(!((a[i]+b[i])&1));x[i]=(a[i]+b[i])/2;}
 return x;
}
// Project rays to the opposite face, normalized by edge lengths sqrt(s).
// In barycentric variables a/P, Q(a) is the squared vector norm,
// L(a) the affine interpolation of the three s_i.
struct Cone {
 A l,r,y;
 Z low=0,high=0;
 void init(const Box&b,int j){
  for(int i=0;i<3;i++){
   l[i]=b.l[inc[j][i]];r[i]=b.r[inc[j][i]];y[i]=b.l[inc[j][i]^1];
  }
 }
 W opp(const A&a)const{
  return W(a[0])*a[1]*y[2]+W(a[1])*a[2]*y[0]+W(a[2])*a[0]*y[1];
 }
 Point make(A a)const{
  assert(a[0]>=0&&a[1]>=0&&a[2]>=0&&a[0]+a[1]+a[2]==P);
  Z m=a[0]*l[0]+a[1]*l[1]+a[2]*l[2],M=a[0]*r[0]+a[1]*r[1]+a[2]*r[2];
  W b=opp(a);
  Z t=clamp(Q*P/2,m,M);
  // L(L-1) + sum a_i a_j s_ij >= 0 implies L >= sqrt(Q).
  bool safe=W(t)*(t-Q*P)+Q*b>=0;
  return {a,m/P,M,W(M)*P-b,safe};
 }
 Point edge(Point a,Point b,int n)const{
  assert(!a.high&&b.high);
  for(int i=0;i<n;i++){
   Point m=make(mid(a.a,b.a));
   if(m.high)b=m;else a=m;
  }
  return b;
 }
 void chargeLow(const Point&a,const Point&b,const Point&c){
  if(low>100*Q)return;
  Z d=ceilq(W(det(a.a,b.a,c.a))*Q,P2);
  Z v=2*fm(fm(a.L,b.L),c.L);
  assert(v>0);
  low=min(101*Q,low+ceilq(W(d)*Q,v));
 }
 void chargeHigh(const Point&a,const Point&b,const Point&c){
  Z d=floorq(W(det(a.a,b.a,c.a))*Q,P2);
  A x;for(int i=0;i<3;i++)x[i]=a.a[i]+b.a[i]+c.a[i];
  W z=a.bare+b.bare+c.bare+W(3)*P*(a.U+b.U+c.U)-opp(x);
  Z u=max(Q/128,ceilq(z,12*P2));
  Z v=2*cm(u,root(one(u)).r);
  high+=floorq(W(d)*Q,v);
 }
 void check(Point a,Point b,Point c,int n){
  if(a.high&&!b.high)swap(a,b);
  if(b.high&&!c.high)swap(b,c);
  if(a.high&&!b.high)swap(a,b);
  if(a.high)return chargeHigh(a,b,c);
  if(!c.high)return chargeLow(a,b,c);
  Point x=edge(a,c,n);
  if(!b.high){
   Point y=edge(b,c,n);
   chargeLow(a,b,x);chargeLow(x,b,y);chargeHigh(c,x,y);
  }else{
   Point y=edge(a,b,n);
   chargeHigh(b,c,x);chargeHigh(x,b,y);chargeLow(a,x,y);
  }
 }
 void split(int n){
  Point a[3]={make({P,0,0}),make({0,P,0}),make({0,0,P})};
  if(n<0)return check(a[0],a[1],a[2],8);
  Point o=make({P/3,P/3,P/3});
  for(int i=0;i<3;i++){
   Point x=a[i],y=a[(i+1)%3],m=make(mid(x.a,y.a));
   check(x,m,o,n);check(y,m,o,n);
  }
 }
};
}
