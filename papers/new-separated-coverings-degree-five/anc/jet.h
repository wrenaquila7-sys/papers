#pragma once
#include "fixed.h"
#include <numeric>
const I pi{3141592653589793LL,3141592653589794LL};
const I db=5*rt(5)*pi/24;
const I mu=db*(q(5,12)+I(25)/(4*pi)*(1-I(2)/rt(3)));
const I om=rt(27)/(4*mu),vc=db/mu;
I atanpos(I x){
    // 0 <= x <= 1. One half-angle reduction.
    I v=x/(1+rt(1+sq(x)));
    assert(v.a>=0&&v.b<42*(K/100));
    I z=-sq(v),s=q(1,39);
    for(int i=37;i>=1;i-=2)s=q(1,i)+z*s;
    return 2*v*s+I(-1,1);
}
I atanpt(Z x){
    if(x<0)return -atanpt(-x);
    if(x>K)return pi/2-atanpos(I(1)/point(x));
    return atanpos(point(x));
}
I atanI(I x){return I(atanpt(x.a).a,atanpt(x.b).b);}
struct J{
    I v;Six g;Z e;
    J(I x=0):v(x),g{},e(0){}
    Z rad()const{Z r=e;for(I x:g)r+=x.absmax();return r;}
    Z lo()const{return v.a-rad();}
    Z hi()const{return v.b+rad();}
};
J var(int i,I x){
    Z m=x.mid();
    J a(point(m));a.g[i]=point(max(x.b-m,m-x.a));
    return a;
}
J operator+(const J& x,const J& y){
    J z(x.v+y.v);
    for(int i=0;i<6;i++)z.g[i]=x.g[i]+y.g[i];
    z.e=x.e+y.e;
    return z;
}
J operator-(J x){
    x.v=-x.v;
    for(I& y:x.g)y=-y;
    return x;
}
J operator-(const J& x,const J& y){return x+(-y);}
J operator*(I x,const J& y){
    J z(x*y.v);
    for(int i=0;i<6;i++)z.g[i]=x*y.g[i];
    z.e=upper(W(x.absmax())*y.e);
    return z;
}
J operator*(int x,const J& y){return I(x)*y;}
J operator*(const J& x,const J& y){
    J z(x.v*y.v);
    for(int i=0;i<6;i++)z.g[i]=x.v*y.g[i]+y.v*x.g[i];
    z.e=upper(W(x.v.absmax())*y.e)+upper(W(y.v.absmax())*x.e)+upper(W(x.rad())*y.rad());
    return z;
}
J sq(const J& x){return x*x;}
J inv(const J& x){
    assert(x.lo()>0);
    J z(I(1)/x.v);
    I h=sq(z.v);
    for(int i=0;i<6;i++)z.g[i]=-h*x.g[i];
    z.e=(h*(point(x.e)+sq(point(x.rad()))/point(x.lo()))).b;
    return z;
}
J sqrtJ(const J& x){
    assert(x.lo()>0);
    J z(rt(x.v));
    I h=I(1)/(2*z.v);
    for(int i=0;i<6;i++)z.g[i]=h*x.g[i];
    I u=point(x.rad())/(z.v+rt(point(x.lo())));
    z.e=(h*(point(x.e)+sq(u))).b;
    return z;
}
bool angle(const J& p,const J& q,J& z){
    I d=sq(p.v)+sq(q.v);
    I w=rt(sq(point(p.rad()))+sq(point(q.rad())));
    I s=rt(d);
    if(q.lo()<=0||20*w.b>=17*s.a||s.a<=0)return false;
    z.v=pi/2-atanI(p.v/q.v);
    for(int i=0;i<6;i++)z.g[i]=(p.v*q.g[i]-q.v*p.g[i])/d;
    z.e=(point(p.e+q.e)/s+sq(w)/(2*s*(s-w))).b;
    return true;
}
