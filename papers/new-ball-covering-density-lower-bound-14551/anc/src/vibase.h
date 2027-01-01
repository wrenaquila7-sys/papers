// Fixed point intervals with Q=2^42. Assertions and overflow checks required.
#include <array>
#include <cmath>
#include <cassert>
#include <algorithm>
#include <set>
#include <thread>
#include <atomic>
#include <cstdlib>
#include <fstream>
#include <vector>
#include <numeric>
#include <cstdio>
#include <cstdint>
#include <chrono>
#include <string>
using namespace std;
#ifdef NDEBUG
#error assertions are required
#endif
using Z=int64_t;
using W=__int128;
constexpr int prec=42;
constexpr Z Q=Z(1)<<prec,G=2097152,Knot=Q/G;
Z cast(W x){assert(INT64_MIN<x&&x<INT64_MAX);return Z(x);}
Z fm(Z a,Z b){return cast(W(a)*b>>prec);}
Z cm(Z a,Z b){return cast((W(a)*b+Q-1)>>prec);}
Z floorq(W a,W b){assert(b>0);return cast(a/b-(a%b<0));}
// All signed overflow is fatal. All quotients are outward.
struct I{
 Z l=0,r=0;
 I(int a=0):l(a*Q),r(l){}
 I(Z p,Z q):l(p),r(q){assert(l<=r);}
};
I one(Z a){return {a,a};}
I rat(Z a,Z b){return {floorq(W(a)*Q,b),-floorq(-W(a)*Q,b)};}
I lo(I t){return one(t.l);} I hi(I t){return one(t.r);}
I unite(I x,I y){return {min(x.l,y.l),max(x.r,y.r)};}
I in(I a,I b){return {max(a.l,b.l),min(a.r,b.r)};}
I operator+(I a,I b){return {a.l+b.l,a.r+b.r};}
I operator-(I a,I b){return {a.l-b.r,a.r-b.l};}
I operator-(I a){return {-a.r,-a.l};}
I operator*(I a,I b){
 W x=W(a.l)*b.l,y=W(a.l)*b.r,z=W(a.r)*b.l,w=W(a.r)*b.r;
 return {cast(min({x,y,z,w})>>prec),cast((max({x,y,z,w})+Q-1)>>prec)};
}
I operator*(int a,I x){return a<0?I(a*x.r,a*x.l):I(a*x.l,a*x.r);}
I sq(I a){
 Z m=max(abs(a.l),abs(a.r));Z n=max({a.l,-a.r,Z(0)});
 return {fm(n,n),cm(m,m)};
}
I part(I a,int b){assert(b>0);return {a.l/b-(a.l%b<0),a.r/b+(a.r%b>0)};}
I inv(I a){assert(a.l>0);return {cast(W(Q)*Q/a.r),cast((W(Q)*Q+a.l-1)/a.l)};}
I operator/(I a,I b){
 assert(b.l>0);return {floorq(W(a.l)*Q,a.l>=0?b.r:b.l),-floorq(-W(a.r)*Q,a.r>=0?b.l:b.r)};
}
Z magnitude(I a){return max(-a.l,a.r);}
Z isqrt(Z p){
 assert(p>=0); W n=W(p)*Q;
 Z x=(Z)sqrt(double(p)*Q);
 assert(x>=0&&x<(Z(1)<<54));
 while(W(x)*x>n)--x;
 while(W(x+1)*(x+1)<=n)++x;
 return x;
}
#if P03_FAST
I root(I a){
 Z x=isqrt(a.r);
 return {a.l==a.r?x:isqrt(a.l),x+(W(x)*x<W(a.r)*Q)};
}
#else
I root(I a){Z x=isqrt(a.r);return {isqrt(a.l),x+(W(x)*x<W(a.r)*Q)};}
#endif
I positive(I x){assert(x.r>=0);return {max(Z(0),x.l),x.r};}
I phi[19],PI,C,VB,Kappa,Target;
I atan0(I z){ // 0 .. .5, S_18 <= atan(z)/z <= S_19
 assert(z.l>=0&&z.r<=Q/2+4);
 I t=sq(z),p=unite(0,phi[18]);
 for(int i=17;i>=0;--i)p=phi[i]-t*p;
 return z*p;
}
I atanunit(I z){
 assert(z.l>=0&&z.r<=Q);
 if(z.r<=Q/2)return atan0(z);
 if(z.l>=Q/3+1)return part(PI,4)-atan0((1-z)/(1+z));
 return unite(atan0(lo(z)),part(PI,4)-atan0((1-hi(z))/(1+hi(z))));
}
I slowAngle(Z y,Z x){
 assert(y>=0);
 if(x==0)return part(PI,2);
 if(x<0)return PI-slowAngle(y,-x);
 if(y>x)return part(PI,2)-atanunit(rat(x,y));
 return atanunit(rat(y,x));
}
// Exact angle reduction. For 0 <= y <= x, k=floor(128y/x) and
// z=(128y-kx)/(128x+ky) in [0,1/128). atan(y/x)=atan(k/128)+atan(z).
I angleTable[129];
I angle(Z y,Z x){
 assert(y>=0);
 if(x==0)return part(PI,2);
 if(x<0)return PI-angle(y,-x);
 if(y>x)return part(PI,2)-angle(x,y);
 int k=int(128*y/x);
 Z u=128*y-Z(k)*x,v=128*x+Z(k)*y;
 assert(k>=0&&k<=128&&u>=0&&u<x);
 if(!u)return angleTable[k];
 Z t=cast(W(Q)*u/v);
 assert(t>=0&&t<Q/128);
 Z t2=fm(t,t),t3=fm(t2,t),t5=fm(t3,t2),p=t-t3/3+t5/5;
 // atan is 1-Lipschitz, and Q*(1/128)^7/7 < 1.
 // Floors of powers lose <1,2,4 units at t^2,t^3,t^5, respectively.
 return angleTable[k]+I(p-6,p+6);
}
I at2(I y,I x){
 assert(y.l>=0);
 Z l=(x.r==0&&y.l==0)?0:angle(x.r>=0?y.l:y.r,x.r).l;
 Z h=(x.l==0&&y.l==0)?PI.r:angle(x.l<=0?y.l:y.r,x.l).r;
 return {l,h};
}
void constants(){
 for(int i=0;i<19;i++)phi[i]=rat(1,2*i+1);
 PI=16*atan0(rat(1,5))-4*atan0(rat(1,239));
 for(int k=0;k<=128;k++)angleTable[k]=slowAngle(k,128);
 C=inv(PI-6*atan0(inv(root(8))));
 VB=root(rat(108,125));Target=PI*C/(3*VB);
 Kappa=C*(1+part(PI,15)-2*inv(root(3)));
 for(I u:{PI,C,VB,Target,Kappa})printf(" [%lld,%lld]/2^42",(long long)u.l,(long long)u.r);
 puts("");
}
// opposite edges have successive indices 2i,2i+1
constexpr int a[6]={0,2,0,1,0,1},b[6]={1,3,2,3,3,2};
int e[4][4],adj[6][4],fidx[6][2];
using Tuple=array<int,6>;
using Vec=array<I,6>;
