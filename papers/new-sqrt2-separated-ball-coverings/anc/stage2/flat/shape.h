#pragma once
#include "prices.h"
namespace mix {
struct Axis {
    J a,a2,rho,tx;
    Axis(I range):a(J(range)),a2(sq(a)),rho(sqrtJ(J(K)-a2)),tx(pt(3*K/2)*a2){}
};
struct Spoke{
    J z,r,u,v,p,q,k;
    bool ok=true;
    Spoke(const Axis& a,const J& l,const J& h){
        u=frac(8,3)*l;v=frac(8,3)*h;
        z=divpos(frac(2,3),a.a.span())*(l-h);
        J r2=frac(4,3)*(l+h)-a.a2-sq(z);
        k=frac(2,3)*(l+h)-a.a2;
        if(r2.hi()<K||(k.lo()>0&&(sq(k)-(J(K)-a.a2)*r2).lo()>0)){ok=false;return;}
        if(r2.lo()<=0)throw 1;
        r=sqrtJ(r2);p=sqrtJ(u);q=sqrtJ(v);
    }
};
bool wedge(const Axis& A,const Spoke& B,const Spoke& C,const J& gap,Wedge& E){
    if(!B.ok||!C.ok)return false;
    const auto &r=B.r,&s=C.r,&z=B.z,&w=C.z,&a=A.a;
    auto [u,c]=sincosJ(gap);
    J rs=r*s,cs=2*(c*rs),r2=sq(r),s2=sq(s);
    J R=r2+s2-cs,Q=R+sq(z-w);
    if(Q.hi()<2*K||Q.lo()>4*K)return false;
    if((sq(B.k)*s2+sq(C.k)*r2-cs*(B.k*C.k)-(J(K)-A.a2)*sq(rs*u)).lo()>0)return false;
    if(Q.lo()<=0)throw 1;
    J *t=E.t,*T=E.T;
    I d=pt(3*K/8);
    T[0]=A.tx;T[1]=d*Q;T[2]=d*B.u;T[3]=d*C.v;T[4]=d*C.u;T[5]=d*B.v;
    t[0]=gap;
    J v=rs*u,vol=a*v;
    if(vol.hi()<K/4)return false;
    J P=sq(v)-A.a2*R+r2*sq(w)+s2*sq(z)-cs*(z*w);
    t[1]=angleJ(P,2*(vol*sqrtJ(Q)));
    J F=a*(r-c*s),G=r*w-c*(s*z),H=a*(s-c*r),I0=s*z-c*(r*w);
    t[2]=angleJ(F+G,u*(s*B.p));t[5]=angleJ(F-G,u*(s*B.q));
    t[4]=angleJ(H+I0,u*(r*C.p));t[3]=angleJ(H-I0,u*(r*C.q));
    E.y=om*(gap+t[1]+t[2]+t[3]+t[4]+t[5]-J(fracpi(2,1))-pt(K/2)*db*vol);
    return true;
}
}
