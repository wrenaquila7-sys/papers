#ifdef NDEBUG
#error need assertions
#endif
#include <cmath>
#include <limits>
#include <algorithm>
#include <bit>
#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <fstream>
#include <cassert>
using namespace std;
static_assert(numeric_limits<double>::is_iec559 && sizeof(double)==8);
double dn(double x){
 if(x==0.)return -0x1p-1074;
 return bit_cast<double>(bit_cast<uint64_t>(x)+(x<0?1:-1));
}
double up(double x){return -dn(-x);}
struct I{
 double l,h;
 I():l(0),h(0){}
 I(int x):l(x),h(x){}
 I(double x):l(dn(x)),h(up(x)){}
 I(double a,double b):l(a),h(b){assert(l<=h && isfinite(l)&&isfinite(h));}
 double mid() const{return (l+h)*.5;}
 double width() const{return h-l;}
 bool pos()const{return l>0;}
};
I pt(double x){return I(x,x);}
I low(I x){return pt(x.l);}
I high(I x){return pt(x.h);}
I operator+(I x,I y){return {dn(x.l+y.l),up(x.h+y.h)};}
I operator-(I x){return {-x.h,-x.l};}
I operator-(I x,I y){return x+(-y);}
I operator*(I x,I y){
 if(x.l>=0&&y.l>=0)return {dn(x.l*y.l),up(x.h*y.h)};
 double a=x.l*y.l,b=x.h*y.h,c=x.l*y.h,d=x.h*y.l;
 return {dn(min(min(a,b),min(c,d))),up(max(max(a,b),max(c,d)))};
}
I inv(I x){assert(x.h<0||x.l>0);return {dn(1/x.h),up(1/x.l)};}
I operator/(I x,I y){return x*inv(y);}
I sq(I x){I t=x*x;return I(max(t.l,0.),t.h);}
I cb(I x){return x*sq(x);}
I root(I x){assert(x.h>=0);return I(max(0.,dn(sqrt(max(0.,x.l)))),up(sqrt(x.h)));}
I absI(I x){if(x.h<=0)return -x;if(x.l>=0)return x;return I(0,max(x.h,-x.l));}
I hull(I x,I y){return {min(x.l,y.l),max(x.h,y.h)};}
I meet(I x,I y){return {max(x.l,y.l),min(x.h,y.h)};}
I imin(I x,I y){return {min(x.l,y.l),min(x.h,y.h)};}
I imax(I x,I y){return -imin(-x,-y);}
I sym(double d){return I(-d,d);}
ostream& operator<<(ostream&o,I t){return o<<"["<<t.l<<","<<t.h<<"]";}
const I l0=.68,mu0=.97;
#include "bounds.h"
I c=I(2)/3,pa=root(a);

using Vec=vector<I>;
I rd(ifstream&f){
 string x,y; f>>x>>y;assert(f.good());
 auto get=[](string s){
   bool neg=s[0]=='-';I u=0;
   for(int j=neg;j<(int)s.size();j++){assert(isdigit(s[j]));u=u*10+(s[j]-'0');}
   return (neg?-u:u)/pt(1e22); // 10^22 exact
 };
 return hull(get(x),get(y));
}
Vec readv(ifstream&f,int n=0){
 if(!n)f>>n;
 assert(n>0&&n<1000);
 Vec p(n); for(I&v:p)v=rd(f);return p;
}
Vec diff(Vec p){ for(int j=1;j<(int)p.size();j++)p[j-1]=p[j]*j;p.pop_back();return p;}
I poly(const Vec&p,I x,double d=0){
 I t;for(int i=(int)p.size()-1;i>=0;i--)t=t*x+p[i];return t+sym(d);
}
struct P{
 Vec f,df,dd;
 void set(Vec v){f=v;df=diff(f);dd=diff(df);}
 I operator()(I x,int j=0,double d=2e-15)const{return poly(j==0?f:j==1?df:dd,x,d);}
};
struct V{
 I u,w,a0,b0,du,dw,da,db,dda,ddb;
 // first four pre coordinates are rU,rW,A,B. derivatives wrt r.
 V operator+(const V &z) const{return {u+z.u,w+z.w,a0+z.a0,b0+z.b0,du+z.du,dw+z.dw,da+z.da,db+z.db,dda+z.dda,ddb+z.ddb};}
 V operator*(I k) const{return {u*k,w*k,a0*k,b0*k,du*k,dw*k,da*k,db*k,dda*k,ddb*k};}
};
struct Params{I h,L,r,Wc,p,v,f,dc,capA,capB,alpha,beta,gam,gap,ratio;};
struct Model{
 I t,D1,q1,qb;
 bool cross;
 P base[2][4],lo[4],fr,ga;
 Vec fp,E,Z;
 V eB,dB;
 Model(ifstream&in,bool x):cross(x){
    t=x?I(.5):(3-root(5))/8; D1=rd(in);q1=q(1);qb=q(b);
    for(auto&row:base)for(auto&f:row)f.set(readv(in));
    int n;in>>n;assert(n==350);for(auto&f:lo)f.set(readv(in,n));
    fr.set(readv(in));ga.set(readv(in));
    in>>n;assert(n==64);fp=readv(in,n);E=readv(in,n);Z=readv(in,n);
    eB=pre(root(b),0);dB=pre(root(b),1);
 }
 I q(I y)const{return root(1-t*y);}
 V pre(I r,int j,bool all=true)const{
    const auto &f=base[j];
    I z=meet((pa-r)/(pa-c*r),I(-1,1)),dz=-(1-c)*pa/sq(pa-c*r),ddz=dz*2*c/(pa-c*r);
    V v{f[0](z),f[1](z),f[2](z),f[3](z),f[0](z,1)*dz,f[1](z,1)*dz,f[2](z,1)*dz,f[3](z,1)*dz};
    if(all){
       v.dda=f[2](z,2)*sq(dz)+f[2](z,1)*ddz;
       v.ddb=f[3](z,2)*sq(dz)+f[3](z,1)*ddz;
    }
    return v;
 }
 V lowextras(I r,I gamma,I gap)const{
    I x=3*(sq(r)-a);assert(absI(x).h<.83);
    auto g=[&](int j,int k){return lo[j](x,k,1e-14);};
    I A=g(1,0),B=g(3,0),Z=g(0,0),W=g(2,0);
    I Ax=g(1,1),Bx=g(3,1),Zx=g(0,1),Wx=g(2,1);
    I Axx=g(1,2),Bxx=g(3,2);
    return V{r*Z,r*W,A,B,Z+6*sq(r)*Zx,W+6*sq(r)*Wx,6*r*Ax,6*r*Bx,
       6*Ax+36*sq(r)*Axx,6*Bx+36*sq(r)*Bxx}*gamma+
       V{0,r*Z,0,A,0,Z+6*sq(r)*Zx,0,6*r*Ax,0,6*Ax+36*sq(r)*Axx}*gap;
 }
 V post(I r,Params p) const{return pre(r,0)*p.beta+pre(r,1)*p.alpha+lowextras(r,p.gam,p.gap);}
 struct Cap{I A,B,U,W,phi,Aratio;};
 // input z = sqrt((r-a)/(b-a)), normalized by (b-r)^2
 Cap upper(I z)const;
 Params parameters(I x,bool hi)const;
};
Model::Cap Model::upper(I z)const{
 constexpr int n=64; // Taylor degrees 0..63 in each kernel.
 const I w=meet(1-sq(z),I(0,1)),d=(1-z)/(1+z),ds=b-a;
 Vec W(n);W[0]=1;for(int j=1;j<n;j++)W[j]=W[j-1]*w;
 Vec T(2*n+1);
 I s;
 for(int i=0;i<n;i++)s=s+fp[i]*W[i]/(i+1);
 for(int j=0;j<n;j++){
   I f=E[j]*W[j];
   T[j+1]=T[j+1]-f*s/(j+1);
   for(int i=0;i<n;i++)T[i+j+2]=T[i+j+2]+f*fp[i]*W[i]/(i+1)/(i+j+2);
 }
 for(int i=1;i<=2*n;i++)T[0]=T[0]-T[i];
 Vec U(3*n);
 for(int j=0;j<n;j++)for(int i=0;i<=2*n;i++)U[i+j]=U[i+j]+Z[j]*W[j]*T[i];
 Vec V(4*n);
 // divide U by y-1
 for(int i=0;i<4*n;i++)V[i]=2*((i<3*n?U[i]:I(0))+(i?V[i-1]*w*ds:I(0)));
 I A,B;
 static Vec m[4*n];
 if(m[0].empty()){
    for(int i=0;i<4*n;i++){
       m[i]={inv(i+1)};
       for(int j=0;j<i;j++)m[i].push_back(m[i].back()*(i-j)/(i+j+2));
    }
 }
 for(int i=0;i<4*n;i++){
    I M=hull(poly(m[i],low(d)),poly(m[i],high(d)));
    if(i<3*n)A=A+U[i]*M;
    B=B+(V[i]-(i<3*n?a*i*U[i]/ds:I(0)))*M;
 }
 I err=sym(1e-13);
 return {A*(1-z)+err,B*(1-z)+err,U[0]+err,V[0]+err,s*E[0]+err,(A+err)/((1+z)*ds)};
}
Params Model::parameters(I x,bool hi)const{
 I r=hi?a+(b-a)*sq(x):1+x/3;
 Cap cap;
 I C,g,dx;
 if(hi) cap=upper(x);
 else{
    C=fr(x); g=ga(x); dx=D1-C/q1;
    V v=dB+eB*(-C)+lowextras(root(b),g,dx);
    cap={v.a0,v.b0,v.u/root(b),v.w/root(b),0,0}; // phi computed below
 }
 auto line=[](V v){return v.b0+b*v.da/(2*root(b));};
 I tc=cap.B+b*(cap.U-cap.A)/(2*(b-a));
 I te=line(eB),td=line(dB);
 I det=tc*dB.a0-td*cap.A;
 I h=(tc*eB.a0-te*cap.A)/det,L=(td*eB.a0-te*dB.a0)/det;
 V p=eB+dB*(-h);
 I U=p.u/root(b)+L*cap.U, W=p.w/root(b)+L*cap.W;
 I phiE=1/(b*root(b)*qb);
 I phiD=dB.u/root(b)*qb+(b-1)*((dB.du-dB.u/root(b))*qb/(2*b)-dB.u/root(b)*t/(2*qb));
 I dlt=hi?(b-a)*(1-sq(x)):I(1);
 I f=(dlt*(phiE-h*phiD)+L*(hi?cap.phi:phiD-C*phiE))/qb;
 return {h,L,r,L*cap.W,U,-W,f,dlt,L*cap.A,L*cap.B,L-h,1-L*C,L*g,L*dx,L*cap.Aratio};
}
uint64_t calls=0;
template<int n,class F> void divide(array<I,n> x,F &test,int depth=0){
 ++calls;
 int i=test(x,false);
 if(i<0)return;
 if(depth>80||x[i].width()<1.e-12){
   cerr<<"FAIL ";for(I a:x)cerr<<a<<" ";cerr<<"\n";test(x,true);abort();
 }
 double m=x[i].mid();auto y=x;
 x[i].h=m;y[i].l=m;
 divide<n>(x,test,depth+1);divide<n>(y,test,depth+1);
}
template<class F>void split(I x,F f,int d=0){
 ++calls;
 if(f(x,false))return;
 if(d>36){cerr<<"FAIL "<<x<<"\n";f(x,true);abort();}
 double m=x.mid();split(I(x.l,m),f,d+1);split(I(m,x.h),f,d+1);
}
struct Corr{
 I x,k,x3,D,G,K,dK,dD,dG; // k^1.5 times D,G,K and their log derivatives
 Corr(I xx):x(xx),k(sq(x)),x3(k*x),D(.76-(7.58+.36*k)*x3),G(-.245+(2.855+.97*k)*x3),
 K(-.40+.81*x-(.13+.735*k)*x3),dK(.60-.81*x-.735*x3*k),dD(-1.14-.36*k*x3),dG(.3675+.97*k*x3){}
};
void tet(){
 auto P=[](auto ar,bool print){
    I x=ar[0],w=ar[1];Corr c(x);I k=c.k,m=k*w;
    I z=cb(w)*sq(k)*(c.D/12+c.G*(10*m-3*k)/31);
    I ph=l0/3-z-4*sq(c.G*sq(sq(w))*cb(k))/(9*31*31*l0);
    if(print)cerr<<"P "<<ph<<"\n";
    if(ph.pos())return -1;
    return x.width()>w.width()?0:1;
 };
 divide<2>({I(0,1),I(0,1)},P);
 auto Q=[](auto ar,bool print){
    I x=ar[0],r=ar[1],u=ar[2];Corr c(x);I k=c.k,h=k*r,w=imax(0,1-r),m=k*w;
    I R=inv(imax(w,.01)),d=root(m*h*u/3);
    I C=imin(4*m+4*d,4*m-12*m*u+20*d);
    I F=hull(-8*m-4*d,C);
    I A=l0*(R-2*sq(k)+b*u*sq(R)*(1+2.25*u*r*R));
    I X=4-4.25*k+3.25*h;
    I Y=6+(-210*sq(k)+h*(327*k-148*h))/31;
    I z=A+k*(2*reserveB*c.x3-c.D*X-c.G*Y-9*m*u*(c.D/4+c.G*(32*m-9*k+F)/31));
    if(print)cerr<<"Q "<<z<<" "<<A<<" "<<X<<" "<<Y<<"\n";
    if(z.pos())return -1;
    return x.width()*3>max(r.width(),u.width()*.4)?0:r.width()>u.width()*.4?1:2;
 };
 divide<3>({I(0,1),I(0,1),I(0,1)},Q);
 cout<<"tet "<<calls<<endl;
}
#include "run.h"
