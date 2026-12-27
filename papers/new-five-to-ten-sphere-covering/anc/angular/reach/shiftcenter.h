#pragma once
#include "fixed.h"
struct Root{
    Aff t,r,K,U,T,x,m,m1,g,h,l;
    AInt p; const Fixed& fx;
    Param q;
    Aff ma[2][O+2],ga[O+2],dm0[O+2];
    Aff eval(Aff*a,Aff x,double eps=2.e-11){
        assert(x.range().mag()<2.22);
        Aff s=a[O];for(int j=O-1;j>=0;j--)s=s*x+a[j];
        return s.widen(eps);
    }
    Root(I t0,I r0): t(ay(t0)),r(ax(r0)),K(r*r),U((K-1)/r/(1-t)),p(t),fx(get(t0)),q(t,r){
        for(int i=0;i<2;i++)p.coeff(i,0,ma[i],O+1);
        ga[0]=1;ga[1]=0;
        for(int j=0;j<O;j++)ga[j+2]=ga[j]*(1+(j-1)*t)/(j+2);
        dm0[0]=Base(t0,r0).d0(0);
        for(int j=0;j<O;j++)dm0[j+2]=(dm0[j]*(1+(j-1)*t)-ma[1][j])/(j+2);
        double a=.8,b=.96;
        for(int j=0;j<20;j++){
            double c=(a+b)*.5,x0=U.c.m*c;
            double y=ma[1][O].c.m;for(int i=O-1;i>=0;i--)y=y*x0+ma[1][i].c.m;
            if(r0.m*c*y>1)b=c;else a=c;
        }
        auto sign=[&](double t){return (r*t*fx.eval(1,U*t)-1).range();};
        double e=std::max(sign(a).hi(),-sign(b).lo());
        bool good=false;
        for(double w=std::max(e*3.,1.e-6);w<.08;w*=1.5){
            if(sign(a-w).hi()<0&&sign(b+w).lo()>0){T=az(box(a-w,b+w));good=true;break;}
        }
        if(!good)std::abort();
        x=U*T;
        m=fx.eval(0,x);m1=fx.eval(1,x);g=eval(ga,x);
        h=r/(1-t)/m;l=h/K;
    }
    Aff delta(){
        Aff v[D+2][D+2],d[D+2],R[D+2],tp[D+2],tt[D+2];
        v[0][0]=m;v[1][0]=m1; d[0]=fx.eval(2,x);
        R[0]=tp[0]=tt[0]=1;
        Aff b=1-t*x*x;
        for(int i=1;i<=D+1;i++){
            R[i]=R[i-1]*r;tp[i]=tp[i-1]*t;tt[i]=tt[i-1]*T;
            Aff a=1+(i-2)*t;
            if(i>=2){
                Aff y= ((a*x*x-1)*v[i-2][0]-x)/(a*b);
                d[i]=d[i-2]+y;
                v[i][0]=v[i-2][0]+t*y;
            }
            v[i][1]=1/a-x*v[i][0];
            for(int j=2;j<=i;j++)v[i][j]=(j-1)*v[i-2][j-2]/a-x*v[i][j-1];
        }
        Aff s;
        for(int k=1;k<=D;k++){
            int i=k+1;
            Aff de=-(i-1)/((1+(i-2)*t)*(1-t))-x*d[i];
            Aff z=tt[k]*(T*d[i]-(1-t)*r*de);
            for(int j=1;j<=k;j++)
                z+=comb(k,j)*tt[k-j]*R[j]*tp[j-1]*(T*v[i][j]-(1-t)*r*v[i][j+1]);
            s+=q.H[k]*z;
        }
        return -s/m;
    }
};
