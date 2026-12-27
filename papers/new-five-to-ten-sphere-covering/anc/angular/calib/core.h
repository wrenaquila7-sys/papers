#pragma once
#include "iv.h"
constexpr int O=38;
constexpr double hc=4e-7, cc=1e-6, gc=2e-6, jc=.005;
constexpr double th=.33;
// polynomial coefficients on parameter rectangles, [-1,1] bounds for Chebyshev supplied by caller
void cheb(I x,I *v,int n){
    I a(x.m);
    v[0]=1;v[1]=a;
    for(int i=2;i<n;i++)v[i]=2*a*v[i-1]-v[i-2];
    for(int i=1;i<n;i++)v[i]=v[i].widen((i*i)*(x.r+1e-15)*1.00001);
}
Coeff params(I t,I r){
    I x[NR],y[NT],w[ND]={};
    cheb((r-1)*400/83-1,x,NR);cheb(t*60-1,y,NT);
    for(int i=0;i<NR;i++)for(int j=0;j<NT;j++){
        I z=x[i]*y[j];
        for(int k=0;k<ND;k++)w[k]+=z*co[i][j][k];
    }
    Coeff h;h.read(w);
    h.H[0]=h.H[0].widen(hc);h.C[0]=h.C[0].widen(cc);
    return h;
}
I poly(const I *a,int n,I x){
    I s=a[n];
    for(int j=n-1;j>=0;j--)s=s*x+a[j];
    return s;
}
I deriv(const I *a,int n,I x){
    I s=a[n]*n;
    for(int j=n-1;j>=1;j--)s=s*x+a[j]*j;
    return s;
}
// power coefficients up to O, divided difference in t of q[m,0] and q[1,0]
struct Base:Integrals{
    I r,K,U,U0;
    I M[3][O+2],G[O+2];
    Coeff coe;
    Base(I t,I r):Integrals(t),r(r),K(r*r),U((K-1)/r/(1-t)),U0((K-1)/(1-t)),coe(params(t,r)){
        for(int j=0;j<3;j++)coeff(j,0,M[j],O+1);
        G[0]=1;G[1]=0;
        for(int j=0;j<O;j++)G[j+2]=G[j]*(1+(j-1)*t)/(j+2);
    }
    I d0(int m){
        I s=stir(t),v(0);
        for(int i=8;i>=0;i--)v=v*t*t+logc[i]*(1-(1<<(2*i+2)));
        I y(1);
        for(int i=5;i>0;i--)y=1+y*s*s/((2*i)*(2*i+1));
        I p=m%2?I(0):SQ*(2*y*v+exp_tiny(s)/(1-t));
        for(int j=m;j>=2;j-=2)p-=q[j-2][0]/(1+(j-2)*t);
        return p.widen(1e-16);
    }
    I dm(int m,I x){
        I v=d0(m),s=v,xx=x*x,b=1;
        // odd coefficients differ from degree 3 on as well
        for(int k=0;k<2;k++){
            v=k?I(0):s;b=k?x:I(1);
            for(int j=k;j<=O-2;j+=2){
                v=(v*(1+(m-1+j)*t)+(m-1)*M[1][j])/(j+2);
                b*=xx;s+=v*b;
            }
        }
        return s.widen(1e-15);
    }
    I eval(const I *a,I x){
        assert(x.mag()<=.82);
        return poly(a,O,x).widen(2e-11);
    }
    I moment(int m,int j,I x){
        I a[O+1];coeff(m,j,a,O);
        return eval(a,x);
    }
    I slope(const I *a,I x){return deriv(a,O,x).widen(2e-14);}
    I root(){
        double a=.70,b=.96;
        auto fn=[&](I T){
            I x=U*T;
            // M10 decreases in x
            return r*T*hull(eval(M[1],I(x.lo())),eval(M[1],I(x.hi())))-1;
        };
        for(int k=0;k<20;k++){
            double c=(a+b)/2;
            if(fn(c).m>0)b=c;else a=c;
        }
        for(double w=1.e-6;w<.05;w*=1.4){
            if(fn(a-w).hi()<=0&&fn(b+w).lo()>=0)return box(a-w,b+w);
        }
        std::abort();
    }
    I mn(I *a,I x){ // M or G between real endpoints, each monotone on x>=0
        if(a==G && x.lo()<0) return hull(I(1),eval(a,std::max(-x.lo(),x.hi())));
        return hull(eval(a,x.lo()),eval(a,x.hi()));
    }
};
struct Center {
    I T,x,m,m1,g,h,l,dp,beta,Q,f0;
    Center(Base &p){
        I r=p.r,t=p.t,K=p.K;
        T=p.root();x=T*p.U;
        m=p.mn(p.M[0],x);m1=p.mn(p.M[1],x);g=p.mn(p.G,x);
        h=r/(1-t)/m;l=h/K;
        I dm=((1-t)*x*m-1)/(1-t*x*x);
        I dm1=(x*m1-1)/(1-t*x*x);
        I dh=-h*dm/m;
        dp=1-r/m*(m1+x*dm1-x*m1*dm/m)/dh;
        Q=-K*h*dp;
        f0=p.coe.L*g/m;
        beta=f0*(1/(m*(1-t*x*x)))/dh/(1-K*dp);
        Q*=beta;
    }
    I delta(Base&p){
        I r=p.r,t=p.t;
        I s;
        for(int k=1;k<=D;k++){
            int m=k+1;
            I dm=p.dm(m,x),de=-(m-1)/((1+(m-2)*t)*(1-t))-x*dm;
            I z=ipow(T,k)*(T*dm-(1-t)*r*de);
            for(int j=1;j<=k;j++)
                z+=comb(k,j)*ipow(T,k-j)*ipow(r,j)*ipow(t,j-1)*
                     (T*p.moment(m,j,x)-(1-t)*r*p.moment(m,j+1,x));
            s+=z*p.coe.H[k];
        }
        return -s/m;
    }
};
inline I fraction(double a,int b){return I(a)/b;}
inline I part(int i,int n){return box(fraction(i,n).lo(),fraction(i+1,n).hi());}
