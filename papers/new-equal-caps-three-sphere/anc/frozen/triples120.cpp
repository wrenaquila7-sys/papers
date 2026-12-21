// A covering by dyadic boxes for z=1+a0-2 cos^2 r and the three inner products.
// All endpoints are exact. Compile g++ -O3 -ffp-contract=off -frounding-math
// No fast-math. The final strict inequalities use directed interval enclosures.
#include <cmath>
#include <cassert>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
using D=double;
inline D down(D x){return nextafter(x,-INFINITY);}
inline D up(D x){return nextafter(x,INFINITY);}
struct I{
 D l,h;
 I(D x):l(x),h(x){}
 I(D a,D b):l(a),h(b){}
 I operator-()const{return {-h,-l};}
};
I operator+(I a,I b){return {down(a.l+b.l),up(a.h+b.h)};}
I operator-(I a,I b){return a+(-b);}
I operator*(I a,I b){
 D x=a.l*b.l,y=a.l*b.h,z=a.h*b.l,w=a.h*b.h;
 return {down(min(min(x,y),min(z,w))),up(max(max(x,y),max(z,w)))};
}
I operator/(I a,I b){
 assert(b.l>0);
 return a*I{down(1/b.h),up(1/b.l)};
}
I root(I a){
 assert(a.h>=0);
 return {down(sqrt(max(0.,a.l))),up(sqrt(a.h))};
}

I phi=(1+root(5))/2,a0=phi/2;

I K(I x){return I(1)/((1+x)*root(1-x*x));}
// The overlap is an integral of (x-cos(2r))*K(x), with K increasing.
I lens(D t,D z){
    if(t==1) return I(lens(.999999,z).l,7);
    I p=a0-z,d=t-p;
    if(d.h<=0)return 0;
    if(d.l<=0)return I(0,1);
    int n=t>.97?16:4;
    // Jensen below, secant above, with density 2u on [0,1].
    I res=0;
    auto cuts=[&](int j){I v=I(n-j)/n;return 1-v*v;};
    I old=K(p);
    for(int i=1;i<=n;i++){
       I l=cuts(i-1),h=cuts(i),m=h*h-l*l;
       I u=2*(h*h*h-l*l*l)/(3*m);
       I b=K(p+d*u);
       I right=p+d*h;
       if(right.h>=1) return I(0,7);
       I now=K(right);
       I chord=(old*(h-u)+now*(u-l))/(h-l);
       res=res+m*I(b.l,chord.h);
       old=now;
    }
    return I(.5)*d*d*res;
}
struct Box{
 D l[4],h[4]; // a>=b>=d with overlaps positive; z
 bool order(){
    for(int i=1;i<3;i++)h[i]=min(h[i],h[i-1]);
    for(int i=2;i>=0;i--){
      l[i]=max(l[i],i==2?l[2]:l[i+1]);
      if(l[i]>h[i])return false;
    }
    
    return l[3]<=h[3];
 }
};
int maxdepth=0;
uint64_t visited=0,success[10]={};
int bound(const Box&box){
 auto l=box.l,h=box.h;
 D z=l[3],Z=h[3];
 if((4*(I(h[0])+h[1]+h[2])+9*Z-3-9*a0).h<=0)return 1; // centroid
 I top=I(475)/1000*Z*Z,B=720*top;
 D L[3],K[3];
 for(int j=0;j<3;j++){
    D t=l[j];
    L[j]=max(0.,lens(t,z).l);
    if(L[j]>B.h)return 2;
    I w=t-a0,v=h[j]-a0;
    int C[]={15,17,18,21,23,26,31,34},k=0;
    while(k<7&&(40*v).h>k+1)++k;
    I S=(w.l<=0)?I(0):w*w*(I(45)/100-I(95)/100*Z*C[k]);
    if(w.l>0){
       I H=top+I(95)/100*Z*v*(1+C[k]*v);
       S=I(max(S.l,(I(L[j])-H).l));
    }
    I rem=B-L[j];
    if(rem.h<=0)return 2;
    K[j]=max(0.,(I(S.l)/rem.h).l);
 }
 if((I(K[0])+K[1]+K[2]).l>1)return 3;
 if((I(L[0])+L[1]).l>B.h)return 4;
 auto enough=[&](D U){
   if(U<=0)return true;
   if((I(L[0])+L[1]+L[2]-U).l>B.h)return true;
   I pay=0;
   for(int j=0;j<3;j++){
     pay=pay+K[j]*(I(max(U,L[(j+1)%3]))+max(U,L[(j+2)%3])-U);
   }
   return pay.l>U;
 };
 if(enough(lens(h[2],Z).h))return 5;
 I a=h[0],b=h[1],d=h[2],c2=(1+a0-I(Z))/2;
 I det=1+2*a*b*d-a*a-b*b-d*d;
 I A=(1-a)*(1+a-b-d),D=(1-d)*(1+d-a-b),C=(1-b)*(1+b-d-a);
 if(det.l<=0)return 0;
 // For a small barycentric numerator subtract a region missed by the third cap.
 if(D.l<.25){
    I m=1-d*d,c=root(c2),unpaid=0;
    I scale=(a-b*d)/m,init=c*((a+b)/(1+d)-1);
    I len=(root(m*(1-c2))-c*(1-d))/12;
    if(len.l>0)for(int j=1;j<=12;j++){
       I r=len*j, rem=1-(2*c+r)*(2*c+r)/(2*(1+d))-r*r/(2*(1-d));
       if(rem.l<=0)break;
       I E=init+scale*r;
       I frac=.5;
       if(E.h>0){
          I D0=det*rem/m;
          if(D0.l<=0)break;
          I Y=1-E/root(D0);
          if(Y.l<=0)break;
          frac=root(2*Y)/(I(3141592654.)/1.e9);
       }
       unpaid=unpaid+(2*j-1)*frac;
    }
    if(enough((lens(h[2],Z)-unpaid*len*len/root(m)).h))return 8;
 }
 if(min({A.l,C.l,D.l})<=0)return 0;
 I R=det-c2*(A+C+D);
 if(R.h<=0)return 6;
 // 2pi times the triple bound. Coefficient 2/(15*pi).
 I U=2*R*R*root(R)/(15*(I(3141592653.)/1.e9)*c2*root(c2)*A*C*D);
 // secant improvement for 1/((1+sqrt(1+x))^2 sqrt(1+x))
 I w=R/det;
 I s=(A+C+D)/det;
 I b0=1/s;
 I b1=b0+root(s)*det*det*root(det)/(2*(I(3141592654.)/1.e9)*A*C*D);
 if(b1.l<=0||w.l<0)return 0;
 auto F=[&](I q){
   I t=root(1+b0*w*q/c2),u=root(1+b1*w*q/c2);
   return 8/((t+u)*(1+t)*(1+u));
 };
 auto M=[](I y){I x=y*y;return (15*y/8)*(1-x*(I(2)/3-x/5));};
 auto P=[](I y){I x=y*y;return (15*y/8)*(1-x*(1-x*(I(3)/5-x/7)));};
 I total=0,old=F(1);
 for(int k=0;k<10;k++){
   I x=I(k)/10,y=I(k+1)/10,f=1-x*x,g=1-y*y,m=M(y)-M(x),p=P(y)-P(x),val=F(g);
   total=total+(old*(p-g*m)+val*(f*m-p))/(f-g);
   old=val;
 }
 U=U*total;
 if(enough(U.h))return 7;
 return 0;
}
bool verify(Box box,int depth=0){
 if(!box.order())return true;
 visited++;
 maxdepth=max(maxdepth,depth);
 int code=bound(box);
 if(code){success[code]++;return true;}
 int k=0;D w=0;
 for(int j=0;j<4;j++){
   D t=(box.h[j]-box.l[j])*(j==3?3:1);
   if(t>w){k=j;w=t;}
 }
 if(depth>=96||w<1.e-7||visited>400000){
   printf("Unresolved box");
   for(int j=0;j<4;j++)printf(" [%.12g %.12g]",box.l[j],box.h[j]);
   printf("\n");return false;
 }
 D m=.5*(box.l[k]+box.h[k]);
 Box child=box;child.l[k]=m;box.h[k]=m;
 return verify(child,depth+1)&&verify(box,depth+1);
}
int main(int argc,char**argv){
 int i=argc>1?atoi(argv[1]):103;
 assert(i>0&&i<=112);
 D Z=i/8192.;
 assert((K(a0-Z)-I(9)/10).l>0 && (K(a0)-I(95)/100).h<0);
 D lo=0.75;
 bool ok=verify(Box{{lo,lo,lo,0},{1,1,1,Z}});
 printf("z=%.12g %s visits %llu depth %d leaves",Z,ok?"PASS":"FAIL",(unsigned long long)visited,maxdepth);
 for(int j=1;j<=8;j++)printf(" %llu",(unsigned long long)success[j]);
 puts("");
 return ok?0:1;
}
