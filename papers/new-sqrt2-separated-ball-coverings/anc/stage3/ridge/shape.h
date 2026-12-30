#pragma once
#include "prices.h"
namespace mix {
struct Axis {
    J a,a2,rho,tx;
    Axis(I range):a(box(5,range)),a2(sq(a)),rho(sqrtJ(J(K)-a2)),tx(pt(3*K/2)*a2){}
};
struct Spoke {
    J h,z,r,u,v,p,q;
    bool ok;
    Spoke(const Axis& A,const J& H,const J& Z0):h(H),z(Z0),ok(false){
        auto [s,c]=sincosJ(h);
        J d=A.rho*c;
        J k=A.a2+sq(d)-sq(z);
        if(k.lo()<=0){
            // Need a separate coarse exclusion for extreme heights
            assert(false);
        }
        r=d+sqrtJ(k);
        J g=A.a2+r*d,b=A.a*z;
        u=2*(g+b);v=2*(g-b);
        if(u.hi()<2*K||u.lo()>4*K||v.hi()<2*K||v.lo()>4*K)return;
        assert(u.lo()>0&&v.lo()>0);
        p=sqrtJ(u);q=sqrtJ(v);
        ok=true;
    }
};
bool wedge(const Axis& A,const Spoke& B,const Spoke& C,const J& gap,Wedge& E){
    if(!B.ok||!C.ok)return false;
    const auto &r=B.r,&s=C.r,&z=B.z,&w=C.z,&a=A.a;
    auto [u,c]=sincosJ(gap);
    J rs=r*s,cs=2*(c*rs),r2=sq(r),s2=sq(s);
    J R=r2+s2-cs,Q=R+sq(z-w);
    if(Q.hi()<2*K||Q.lo()>4*K)return false;
    assert(Q.lo()>0);
    J *t=E.t,*T=E.T;
    I d=pt(3*K/8);
    T[0]=A.tx;T[1]=d*Q;T[2]=d*B.u;T[3]=d*C.v;T[4]=d*C.u;T[5]=d*B.v;
    t[0]=gap;E.ha=B.h;E.hb=C.h;
    J v=rs*u,vol=a*v;
    if(gap.hi()<rat(12,100)) { E.flat=true;return true; }
    J P=sq(v)-A.a2*R+r2*sq(w)+s2*sq(z)-cs*(z*w);
    t[1]=angleJ(P,2*(vol*sqrtJ(Q)));
    J F=a*(r-c*s),G=r*w-c*(s*z),H=a*(s-c*r),I0=s*z-c*(r*w);
    t[2]=angleJ(F+G,u*(s*B.p));t[5]=angleJ(F-G,u*(s*B.q));
    t[4]=angleJ(H+I0,u*(r*C.p));t[3]=angleJ(H-I0,u*(r*C.q));
    E.y=om*(gap+t[1]+t[2]+t[3]+t[4]+t[5]-J(fracpi(2,1))-pt(K/2)*db*vol);
    return true;
}
}
