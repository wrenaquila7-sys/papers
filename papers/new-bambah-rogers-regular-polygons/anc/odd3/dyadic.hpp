// Endpoints represented as integer multiples of 2^-36, stored exactly
// in binary64. All non-dyadic products and quotients rounded out by
// integer floor/ceiling. No transcendental evaluation is trusted.
#include <cstdint>
using Z=int64_t;
using Wide=__int128_t;
constexpr Z B=Z(1)<<36;
constexpr D unit=0x1p-36;
struct I{
 D l,u;
 I(D x=0):l(floor(x*B)*unit),u(ceil(x*B)*unit){}
 I(D a,D b):l(floor(a*B)*unit),u(ceil(b*B)*unit){}
 D mid()const{return (l+u)*0.5;}
 D wid()const{return u-l;}
 D mag()const{return max(-l,u);}
};
Z raw(D x){
 assert(fabs(x)<=16384&&x*B==Z(x*B));
 return Z(x*B);
}
I pad(D a,D b){assert(a>=-16384&&b<=16384&&a<=b);return {a,b};}
I operator+(I a,I b){return pad(a.l+b.l,a.u+b.u);}
I operator-(I a){return I(-a.u,-a.l);}
I operator-(I a,I b){return a+(-b);}
I grid(Wide l,Wide u){
 assert(l<=u && l>=-Wide(16384)*B && u<=Wide(16384)*B);
 return I(D(l)*unit,D(u)*unit);
}
I operator*(I a,I b){
 Wide al=raw(a.l),au=raw(a.u),bl=raw(b.l),bu=raw(b.u);
 Wide q=al*bl,r=al*bu,s=au*bl,t=au*bu;
 Wide l=min(min(q,r),min(s,t)),u=max(max(q,r),max(s,t));
 // signed shifts round toward -infinity in C++20
 return grid(l>>36,-((-u)>>36));
}
I operator/(I a,I b){
 assert(b.l>0);
 constexpr Wide N=Wide(B)*B;
 return a*grid(N/raw(b.u),(N+raw(b.l)-1)/raw(b.l));
}
I sq(I a){
 if(a.l>0||a.u<0)return a*a;
 return {0,(I(a.mag())*I(a.mag())).u};
}
Z floorroot(D x){
 Wide n=Wide(raw(x))*B;
 Z q=Z(sqrt(x)*B);
 if(Wide(q)*q>n)--q;
 if(Wide(q+1)*(q+1)<=n)++q;
 assert(q>=0&&Wide(q)*q<=n&&Wide(q+1)*(q+1)>n);
 return q;
}
I root(I a){assert(a.u>=0);return grid(floorroot(max(0.,a.l)),floorroot(a.u)+1);}
I ratio(D a,D b){
 // a a positive multiple of 1/16, b a small positive integer
 Z u=Z(a*16), v=Z(b);
 assert(u>0&&v>0&&D(u)==a*16&&D(v)==b);
 return grid(Wide(u)*B/(16*v),(Wide(u)*B+16*v-1)/(16*v));
}
