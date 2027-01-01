#include "clip.hpp"

namespace Mix37 {
using namespace Area37;
constexpr Z Qsum=6*Q;
constexpr Z inf=100000*Q;
I price,mu,budget,feeBudget; int markedMode=0;
Z unitprice(Z x){
 if(x>Q/2)x=Q/2;
 // 2 b - mu (1 - 2sqrt(s)/3 - sqrt((1-2s/3)/3)).
 I d=1-part(2*root(one(x)),3)-root(part(1-part(2*one(x),3),3));
 return max(Z(0),(2*feeBudget-mu*d).r);
}
int idx[4][4];
Z capped(W x,W y){
 assert(x>=0&&y>0);
 if(x>=y*inf)return inf;
 return ceilq(x,y);
}
struct TightCone: Cone{
 A z;
 void setup(const Box&b,int j){
  init(b,j);
  for(int i=0;i<3;i++)z[i]=b.r[inc[j][i]^1];
 }
 Z dotL(const Point&a,const Point&b)const{
  W x=0;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)x+=W(a.a[i])*b.a[j]*z[3-i-j];
  return floorq(W(a.L+b.L)*P2-x,2*P2);
 }
 void extraLow(const Point&a,const Point&b,const Point&c){
  if(low>=inf)return;
  Z d=ceilq(W(det(a.a,b.a,c.a))*Q,P2);
  if(!d)return;
  Z v=2*fm(fm(a.L,b.L),c.L);
  Z value=v>0?capped(W(d)*Q,v):inf;
  // Optional solid-angle upper bound for the entire small triangle.
  if(min({l[0],l[1],l[2]})>Q/4){
   auto lower=[&](const Point&t){return isqrt(max(Z(0),dotL(t,t)));};
   auto upper=[](const Point&t){return root(one(max(Z(0),ceilq(t.bare,P2)))).r;};
   Z u=lower(a),w=lower(b),t=lower(c);
   auto mul=[&](const Point&i,const Point&j,const Point&k,Z h){
    Z f=dotL(i,j);
    return fm(f,f>=0?h:upper(k));
   };
   Z q=fm(fm(u,w),t)+mul(a,b,c,t)+mul(b,c,a,u)+mul(c,a,b,w);
   if(q>0)value=min(value,capped(W(2)*d*Q,q));
  }
  low=min(inf,low+value);
 }
 void clip(Point a,Point b,Point c,int n){
  if(a.high&&!b.high)swap(a,b);
  if(b.high&&!c.high)swap(b,c);
  if(a.high&&!b.high)swap(a,b);
  if(a.high)return chargeHigh(a,b,c);
  if(!c.high)return extraLow(a,b,c);
  Point x=edge(a,c,n);
  if(!b.high){
   Point y=edge(b,c,n);
   extraLow(a,b,x);extraLow(x,b,y);chargeHigh(c,x,y);
  }else{
   Point y=edge(a,b,n);
   chargeHigh(b,c,x);chargeHigh(x,b,y);extraLow(a,x,y);
  }
 }
 void trial(int n){
  Point a[3]={make({P,0,0}),make({0,P,0}),make({0,0,P})};
  if(n<0)return clip(a[0],a[1],a[2],8);
  Point o=make({P/3,P/3,P/3});
  for(int i=0;i<3;i++){
   Point x=a[i],y=a[(i+1)%3],m=make(mid(x.a,y.a));
   clip(x,m,o,n);clip(y,m,o,n);
  }
 }
};
// N_i increasing in -s_opposite, separately affine in the four legs,
// and quadratic with quadratic coefficient -1/2 in s_i.
I normal(const Box&box,int i){
 int x=::a[i],y=::b[i],u=::a[i^1],v=::b[i^1];
 auto c=[&](int j,int mask){return mask?box.r[j]:box.l[j];};
 W lo=W(100)*Q*Q,hi=-lo;
#if P03_FAST

 int A=idx[x][u],B=idx[y][u],D=idx[x][v],E=idx[y][v];
 const auto& l=box.l; const auto& r=box.r;
 Z diff=max({r[A]-l[B],r[B]-l[A],r[D]-l[E],r[E]-l[D]});
 for(Z t:{l[i],r[i]}){
    auto bound=[&](Z a,Z b,Z d,Z e,Z opp){
       return W(t)*(a+b+d+e-t-2*opp)-W(a-b)*(d-e);
    };
    // Four nonnegative partial slopes, or exact elimination of d,e.
    if(t>=diff){
       lo=min(lo,bound(l[A],l[B],l[D],l[E],r[i^1]));
       hi=max(hi,bound(r[A],r[B],r[D],r[E],l[i^1]));
    }else for(Z a:{l[A],r[A]})for(Z b:{l[B],r[B]}){
       bool d=t>=a-b,e=t>=b-a;
       lo=min(lo,bound(a,b,d?l[D]:r[D],e?l[E]:r[E],r[i^1]));
       hi=max(hi,bound(a,b,d?r[D]:l[D],e?r[E]:l[E],l[i^1]));
    }
 }
#else
 for(int m=0;m<32;m++){
  Z a=c(idx[x][u],m&1),b=c(idx[y][u],m&2),d=c(idx[x][v],m&4),e=c(idx[y][v],m&8),t=c(i,m&16);
  W z=W(t)*(a+b+d+e-t)-W(a-b)*(d-e);
  lo=min(lo,z-W(2)*t*box.r[i^1]);hi=max(hi,z-W(2)*t*box.l[i^1]);
 }
#endif
 Z width=box.r[i]-box.l[i];
 return {floorq(lo,2*Q),ceilq(4*hi+W(width)*width,8*Q)};
}
// Upper bound for k atan2(a v,z) / v, capped at inf.
// If capped, the corresponding residual test is not used.
Z up(Z k,Z a,Z z,Z v){
 assert(k>0&&a>0&&v>=0);
 Z ans=inf;
 if(z>0)ans=capped(W(k)*a,z);
 if(v>0){
  I theta=at2(one(a)*one(v),one(z));
  ans=min(ans,capped(W(k)*theta.r,v));
 }
 return ans;
}

I gb,goal,slope;
int third[4]={-1,2,0,1};
struct Cost{
 I V;Vec N;
 Z vertex[4]{},due=0,direct=0;
 bool eval(const Box&b,Z&g,int type){
  Vec s,n;
  for(int i=0;i<6;i++){s[i]=one(b.x[i]);n[i]=normal(b,i);}
  I D=volume2(s);
  Z err=0;
  for(int i=0;i<6;i++)err+=cm(magnitude(n[i^1]),b.r[i]-b.x[i]);
  err=(err+1)/2;
  D=D+I(-err,err);
  if(D.r<=0)return true;
  if(D.l<=0){
   Z lower=INT64_MAX;
   for(int m=0;m<64;m++){
    Vec z;
    for(int i=0;i<6;i++)z[i]=one((m>>i&1)?b.r[i]:b.l[i]);
    lower=min(lower,volume2(z).l);
    if(lower<=0)break;
   }
   D.l=max(D.l,lower);
  }
  I v=root(positive(D));V=v;N=n;
#if P03_FAST

  Vec rs;
  for(int i=0;i<6;i++){s[i]=I(b.l[i],b.r[i]);rs[i]=root(s[i]);}
  for(int j=0;j<4;j++){
   auto m=inc[j];
   I z=root(s[m[0]]*s[m[1]]*s[m[2]]);
   for(int t=0;t<3;t++){
    int i=m[t],k=m[(t+1)%3],l=m[(t+2)%3];
    z=z+part(rs[i]*(s[k]+s[l]-s[i^1]),2);
   }
#else
  for(int i=0;i<6;i++)s[i]=I(b.l[i],b.r[i]);
  for(int j=0;j<4;j++){
   auto m=inc[j];
   I z=root(s[m[0]]*s[m[1]]*s[m[2]]);
   for(int t=0;t<3;t++){
    int i=m[t],k=m[(t+1)%3],l=m[(t+2)%3];
    z=z+part(root(s[i])*(s[k]+s[l]-s[i^1]),2);
   }
#endif
   W raw=W(2)*Q*at2(hi(v),hi(z)).l;
   vertex[j]=raw>=W(v.r)*inf?inf:floorq(raw,v.r);
   Z U=0;
   for(int i:inc[j])U+=4*b.r[i]-b.l[i^1];
   if(U<=0)return true;
   U=(U+11)/12;
   U=max(U,Q/64);
   Z w=2*cm(U,root(one(U)).r);
   vertex[j]=max(vertex[j],floorq(W(Q)*Q,w));
#if P03_FAST
   Z m0=cm(cm(rs[m[0]].r,rs[m[1]].r),rs[m[2]].r);
#else
   Z m0=cm(cm(root(s[m[0]]).r,root(s[m[1]]).r),root(s[m[2]]).r);
#endif
   vertex[j]=max(vertex[j],floorq(W(Q)*Q,2*m0));
   direct+=vertex[j];
  }
  g=max(g,direct);
  if(type<0)return false;

  Z wm=0,am=0,wt[4]{},bt[4]{},simple=0,known=0;
  // First one or two disjoint mutually nearest pairs.
  for(int i=0;i<(type==1?2:1);i++){
   Z x=b.r[i],k=unitprice(x);assert(x<=Q/2);
   if(!k)continue;
   I rx=root(I(b.l[i],x));
   Z w=up(k,2*(n[i].l<0?rx.l:rx.r),n[i].l,v.l);
   int p=::a[i],q=::b[i],r=::a[i^1],t=::b[i^1];
   auto H=[&](int r){Z a=max(b.l[idx[p][r]],b.l[i]),e=max(b.l[idx[q][r]],b.l[i]);return max({e,a,a+e-x});};
   auto rad=[&](int r){
    Z a=max(b.l[idx[p][r]],b.l[i]),e=max(b.l[idx[q][r]],b.l[i]);
    Z z=fm(a,e);
    Z a0=isqrt(2*z/3);
    Z y=max(abs(a+b.l[i]-b.r[idx[q][r]]),abs(b.r[idx[p][r]]+x-e));
    return max(a0,isqrt(max(Z(0),a-ceilq(W(y)*y,4*b.l[i]))));
   };
   Z h=fm(rx.l,fm(H(r),rad(t))+fm(H(t),rad(r)));
   if(h>0){
    I rho=root(part(3-2*one(b.l[i]),8));
    w=min(w,capped(W(4)*cm(k,cm(PI.r,rho.r))*Q,h));
   }
   I ratio=PI*root(3)*one(k)/root(rat(8*b.l[i],3*Q));
   am=min(ratio.r,price.r);
   I S=one(b.l[i]);
   I z2=2*S/(9-6*S),z=root(z2),y=root(1-z2);
   I a=one(k)*at2(y,z)/at2(z*y,1+z2);
   am=min(am,a.r);
   wm=2*w;
   simple=min(inf,simple+wm);
   known+=wm>=inf?cm(am,vertex[p]+vertex[q]):min(wm,cm(am,vertex[p]+vertex[q]));
  }

  if(type<2){
   due=min(simple,known+cm(price.r,g-direct));
   return false;
  }
  // Only one mutual pair in types 2..5. Additional arrows share
  // their target bound whenever two arrows enter the same endpoint.
  for(int p=2;p<(type==2?3:4);p++){
   int q=p==2?0:third[type-2],i=idx[p][q],r=::a[i^1],t=::b[i^1];
   Z x=b.r[i],k=unitprice(x);assert(x<=Q/2);if(!k)continue;
   I rx=root(I(b.l[i],x));
   Z w=up(k,2*(n[i].l<0?rx.l:rx.r),n[i].l,v.l);
   auto H=[&](int r){Z a=max(b.l[idx[p][r]],b.l[i]),e=b.l[idx[q][r]];return max(e,a+e-x);};
   auto rad=[&](int r){
    Z a=max(b.l[idx[p][r]],b.l[i]),e=b.l[idx[q][r]];
    Z z=fm(a,e);
    Z a0=isqrt(2*z/3);
    Z y=max(abs(a+b.l[i]-b.r[idx[q][r]]),abs(b.r[idx[p][r]]+x-e));
    return max(a0,isqrt(max(Z(0),a-ceilq(W(y)*y,4*b.l[i]))));
   };
   Z h=fm(rx.l,fm(H(r),rad(t))+fm(H(t),rad(r)));
   if(h>0){
    I rho=root(part(3-2*one(b.l[i]),8));
    w=min(w,capped(W(4)*cm(k,cm(PI.r,rho.r))*Q,h));
   }
   wt[q]=min(inf,wt[q]+w);
   bt[q]=rat(type==4?680:701,1000).r;
   if(type!=4){
    Z hs=(1-root(1-2*part(one(b.l[i]),3))).l;
    if(hs>0)bt[q]=min(bt[q],ceilq(W(k)*Q,hs));
    if(max(b.r[idx[q][r]],b.r[idx[q][t]])<=b.l[i])
      bt[q]=min(bt[q],rat(500,1000).r);
   }
  }
  due=inf;
  // Split off m/Q of the mutual-pair endpoint bound.
  auto offer=[&](Z m){
   if(m<0||m>Q||(m<Q&&wm>=inf))return;
   Z rate=cm(m,am),spent=cm(Q-m,wm)+cm(rate,vertex[0]+vertex[1]);
   for(int q=0;q<3;q++){
    Z u=cm(m,am)*(q<2);
    if(!bt[q])continue;
    Z l=cm(bt[q],vertex[q]);
    if(wt[q]<inf&&wt[q]<=l){spent+=wt[q];continue;}
    if(u+bt[q]<=slope.l){spent+=l;rate=max(rate,u+bt[q]);continue;}
    if(wt[q]>=inf)return;
    Z z=floorq(W(slope.l-u)*Q,bt[q]);
    spent+=cm(z,l)+cm(Q-z,wt[q]);
    rate=slope.l;
   }
   due=min(due,spent+cm(rate,g-direct));
  };
  offer(0);offer(Q);
  for(int q=0;q<2;q++)if(am&&am+bt[q]>slope.l)
    offer(floorq(W(slope.l-bt[q])*Q,am));
  if(wm<inf&&wt[0]<inf&&wt[1]<inf&&wt[2]<inf)
   due=min(due,wm+wt[0]+wt[1]+wt[2]);
  return false;
 }
};
struct Weighted{
 Vec g;
 I d;
 bool init(const Box&b,I base,I extra,int mask){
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
  for(int p=0;p<4;p++){
   I w=(mask>>p&1)?base+extra:base;
   const auto &m=inc[p];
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
   G=G+w*f;
   H=H+w*(z*h-part(f,2))/D;
   for(int j=0;j<6;j++)g[j]=g[j]-2*w*h*u[j];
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


I coeff(I x){
 I u=rat(1,50)-2*sq(x-1);
 return I(max(Z(0),u.l),max(Z(0),u.r));
}
#if P03_FAST
// Direct-mapped, single-worker cache. The hash selects a slot only.
// No result is used unless all six endpoint integers match exactly.
template<class T> struct TripleMemo{
  struct Row { V key{}; T result{}; bool valid=false; };
  Row entries[16384]{};
  template<class F> T obtain(I x,I y,I z,F compute){
    V key={x.l,x.r,y.l,y.r,z.l,z.r};
    uint64_t hash=0;
    for(Z a:key)hash=hash*1000003u+uint64_t(a);
    Row& p=entries[(hash*UINT64_C(11400714819323198485))>>50];
    if(!p.valid||p.key!=key)p=Row{key,compute(),true};
    return p.result;
  }
};
TripleMemo<Z> radiusMemo;
#endif
Z radial(const Box&b,int i){
 int p=::a[i],q=::b[i],r=::a[i^1],t=::b[i^1];
 Z h=(Q*Domain38::sep)/1000-part(one(b.r[i]),4).r;
 auto radius=[&](int v){
  int j=idx[p][v],k=idx[q][v];
#if P03_FAST
  // h depends only on s.r and the compile-time separation.
  return radiusMemo.obtain({b.l[i],b.r[i]},{b.l[j],b.r[j]},{b.l[k],b.r[k]},[&]{
#endif
  Z a=INT64_MAX;
  for(Z s:{b.l[i],b.r[i]})for(Z u:{b.l[j],b.r[j]})for(Z w:{b.l[k],b.r[k]})
   a=min(a,floorq(W(u+w)*2*s-W(s)*s-W(u-w)*(u-w),4*s));
  return isqrt(max(h,a));
#if P03_FAST
  });
#endif
 };
 assert(h>0);
 return fm(isqrt(b.l[i]),fm(radius(r),radius(t)));
}
Z sineFee(const Box&b,int i){
 Z y=coeff(I(b.l[i],b.r[i])).r;
 return y?ceilq(W(y)*Q,radial(b,i)):0;
}
void setup(){
 constants();
 g0=2*root(2)/C;
 gb=5*root(5)*PI*8*root(rat(8,3))/144;
 budget=rat(66,1000);feeBudget=markedMode==1?rat(63,1000):budget;mu=markedMode==2?I(0):markedMode==1?rat(32,100):rat(33,100);slope=markedMode==2?I(1):1+budget-mu;
 price=markedMode==2?rat(700,1000):rat(551,1000);
 for(int i=0;i<6;i++)idx[::a[i]][::b[i]]=idx[::b[i]][::a[i]]=i;
}
int prepare(Box &b){
 b.totalLo=b.totalHi=b.width=0;
 for(int i=0;i<6;i++){
   if(b.l[i]>b.r[i])return 0;
   assert(Q/1024<=b.l[i]&&b.r[i]<=3*Q/2);
   b.x[i]=(b.l[i]+b.r[i])/2;
   b.totalLo+=b.l[i];b.totalHi+=b.r[i];b.width=max(b.width,b.r[i]-b.l[i]);
 }
 return b.totalLo<=Qsum;
}
}
