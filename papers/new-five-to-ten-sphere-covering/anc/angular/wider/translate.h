#pragma once
#include "aff.h"
// polynomial in Y, |Y|<=1, with interval error on last coefficient
constexpr int JET=4;
struct Jet{
    I v[JET+1]={};
    Jet(I x){v[0]=x;}
    Jet(double x=0){v[0]=x;}
    I range(int k=0)const{
        I s;
        for(int i=JET;i>k;i--)s+=v[i].mag();
        return v[k].widen(s.mag());
    }
    Aff limit()const{return {v[0].widen(range(2).mag()),0,v[1]};}
};
inline Jet operator+(Jet a,Jet b){
    for(int i=0;i<=JET;i++)a.v[i]+=b.v[i];
    return a;
}
inline Jet operator-(Jet a){
    for(auto &x:a.v)x=-x;
    return a;
}
inline Jet operator-(Jet a,Jet b){return a+(-b);}
inline Jet operator*(Jet a,Jet b){
    Jet c;
    for(int i=0;i<=JET;i++)for(int j=0;j<=JET;j++){
        if(i+j<=JET)c.v[i+j]+=a.v[i]*b.v[j];else c.v[JET]=c.v[JET].widen((a.v[i]*b.v[j]).mag());
    }
    return c;
}
inline Jet operator*(I a,Jet b){for(auto &x:b.v)x*=a;return b;}
inline Jet operator*(double a,Jet b){return I(a)*b;}
inline Jet operator/(Jet a,double b){return inv(I(b))*a;}
inline Jet operator/(Jet a,Jet b){
    Jet c; I u=inv(b.v[0]);
    for(int i=0;i<JET;i++){
        c.v[i]=a.v[i]*u;
        for(int j=1;j+i<=JET;j++)a.v[i+j]-=c.v[i]*b.v[j];
        for(int j=JET-i+1;j<=JET;j++)a.v[JET]=a.v[JET].widen((c.v[i]*b.v[j]).mag());
    }
    c.v[JET]=a.v[JET]/b.range(); return c;
}
struct Taylor{
    Jet t,q[D+5][D+5]={};
    Taylor(I arg):t(arg.m){
        t.v[1]=arg.r;
        Jet s=stir(t);s.v[0]=s.v[0].widen(2e-25);
        Jet y(1);
        assert(s.range().mag()<.05);
        for(int j=12;j>=1;j--)y=1+y*s/j;
        y.v[0]=y.v[0].widen(1e-25);
        q[0][0]=SQ*y/(1-t);q[1][0]=Jet(PI/2)/(1-t)/q[0][0];
        for(int m=1;m<=D+4;m++){
            Jet u=Jet(1)/(1+t*Jet(m-2));
            if(m>=2)q[m][0]=q[m-2][0]*(1+t*Jet(m-3))*u;
            q[m][1]=u;
            for(int j=2;j<=m;j++)q[m][j]=(j-1)*q[m-2][j-2]*u;
        }
    }
    void coeff(int m,int j,Jet *w,int ord){
        w[0]=q[m][j];w[1]=-(1+m*t)*q[m+2][j+1];
        for(int l=0;l+2<=ord;l++)
            w[l+2]=(j+l+1)*(w[l]*(1+(m-j+l-1)*t))/((l+1)*(l+2));
    }
};
