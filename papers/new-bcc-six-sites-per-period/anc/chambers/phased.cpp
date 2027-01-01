#include<bits/stdc++.h>
using namespace std;
using I=__int128_t;
using Z=long long;
const Z T=65536,D=100000000,L=100000,A=93*L*L/100,unit=10000000000LL;
Z co[T+1],hi[T+1];
Z root(Z x){
    assert(x>=0);
    Z q=Z(sqrt(double(x)));
    while(q*q>x)--q;
    while((q+1)*(q+1)<=x)++q;
    return q;
}
Z whole(Z r,Z w){
    Z z=root((r*r+w*w)*(L*L/1000)/(4*A/1000))+1;
    if(z>=L)return 0;
    I t=L-z;
    return Z(4*t*t*t*(3*z*z+9*z*L+8*L*L)*unit/(I(40)*L*L*L*L*L));
}
struct Proof{
 bool high;Z lo,top,Y,bot,R,E,S,price,bw,bn,boxes=0,terms=0;
 void init(Z a,Z b,bool hi){
    high=hi;
    assert(63500<=a&&a<b&&b<=94400);
    lo=a;top=high?(2*b+2)/3:b;Y=high?(8*b*b+8)/9:b*b;bot=high?top-a:0;R=root(L*L-lo*lo)+1;
    assert(0<E&&E<300000000&&S>0&&S<400000000&&price<=400000);
    assert(bw>=bn&&bw<=3*bn&&bn>0&&16*bw+8*bn==6*(price-L));
 }
 Z angle(Z l){
    if(!l||l*l+2*l*R<=Y)return T;
    Z i=0,j=T;
    while(j-i>1){
        Z k=(i+j)/2;
        if(hi[k]*2*l*R<=D*(l*l-Y))j=k;
        else i=k;
    }
    return j;
 }
 bool ok(Z X,Z t){
    return t*X>2*(price*t-bw*T)&&(high?52:74)*t*X>100*(price*t-bn*T);
 }
 static Z poly(Z b,Z s,Z t){
    return (t-s)*(3*b-t*t-s*t-s*s);
 }
 // lower bound on 36H L^5 / 10^10
 Z value(Z u,Z r,int nz){
    if(u<=0)return 0;
    Z b0=A-r*r+u*u;
    if(b0<=0)return 0;
    Z q0=2*u*u-r*r-top*top;
    Z z0=0,l0=0,v0=0,F0=0,bb=0;
    I sum=0;
    for(int k=0;k<=nz;k++){
        Z z=bot+k*(lo-bot)/nz;
        Z b=b0-(top-z)*(top-z);
        Z q=(q0+2*top*z)/(2*u)+1;
        Z d=root(max(0LL,b));
        Z l=max(-d,q),v=max(l,d);
        Z F=v<=2*L?poly(b,l,v):0;
        if(k&&v<=2*L&&v0<=2*L){
            Z b2=2*(b+bb)+(z-z0)*(z-z0);
            Z g=2*F0+2*F+poly(b2,l+l0,v+v0);
            if(g>0)sum+=I(g)*(z-z0);
        }
        z0=z;l0=l;v0=v;F0=F;bb=b;
    }
    I y=sum*u/unit;
    assert(y>=0&&y<I(1)<<61);
    return Z(y);
 }
 bool test(Z l,Z r){
    Z t=angle(l);
    if(whole(r,top)>=2*S&&ok((whole(r,top)-2*S)*L/E/(high?2:1),t))return true;
    Z base=price*t;
    if(base<min(bw,bn)*T)return true;
    for(auto [n,m]:{pair{12,8},pair{48,12},pair{192,16},pair{768,26},pair{2048,42},pair{8192,64}}){
       I sum=0;
       for(int j=1;j<=n;j++){
          Z u=r*co[(j*t+n-1)/n]/D;
          sum+=value(u,r,m);
       }
       terms+=n;
       I den=I(high?24:12)*n*E*(A/L)*(A/L)*(root(A)+1);
       Z X=Z(sum*L*I(unit)/den);
       if(l*l<A)X=Z(I(X)*l*l/(r*r));
       if(ok(X,t))return true;
       if((r-l)*n>15000)return false;
    }
    return false;
 }
 bool visit(Z l,Z r){
    boxes++;
    if(test(l,r))return true;
    if(r<=l+1){
       cerr<<"failed "<<lo<<" "<<top<<" "<<l<<" "<<r<<" t "<<angle(l)<<endl;
       return false;
    }
    Z k=(l+r)/2;
    return visit(l,k)&&visit(k,r);
 }
};
int main(int argc,char**argv){
 Z t;cin>>t;assert(t==T);
 for(int i=0;i<=T;i++)cin>>co[i]>>hi[i];
 Z a,b,last=63500;
 while(cin>>a>>b){
    if(argc==1)assert(a==last);
    last=b;
    Proof p;
    cin>>p.E>>p.S>>p.price>>p.bw>>p.bn;assert(cin.good());
    for(int h=0;h<2;h++){
    p.init(a,b,h);
    Z r=p.R+root(p.R*p.R+p.Y)+1;
    bool good=p.visit(0,r);
    cout<<a<<" "<<b<<" "<<p.E<<" "<<p.S<<" "<<p.price<<" "<<p.bw<<" "<<p.bn<<" "<<p.boxes<<" "<<p.terms<<" "<<h<<" "<<good<<" "<<1.*clock()/CLOCKS_PER_SEC<<endl;
    if(argc==1)assert(good);
    p.terms=p.boxes=0;
    }
 }
 if(argc==1)assert(last==94400);
}
