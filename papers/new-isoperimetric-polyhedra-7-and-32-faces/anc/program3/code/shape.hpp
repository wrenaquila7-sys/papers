// One side at radius variable r=tan(R/2) and opposite planar chord angle a.
// p = cos(2a), q = sin(2a), D = |1+r^2 exp(2ia)|^2.
#pragma once
inline Trig twice(Trig w){
    return {2*w.s*w.c,sqr(w.c)-sqr(w.s)};
}
inline Trig endpoint(int i,int n){
    REQUIRE(0<=i && i<=n);
    Trig w=trig_point(PI*(std::min(i,n-i)/I(n)));
    if(2*i>n) w.c=-w.c;
    w.s=meet(w.s,I(0,1));
    w.c=meet(w.c,I(-1,1));
    return w;
}
inline Trig angle_range(int i,int n){
    Trig a=endpoint(i,n), b=endpoint(i+1,n);
    I s=hull(a.s,b.s);
    if(2*i<=n && n<=2*(i+1)) s.h=1;
    return {s,hull(a.c,b.c)};
}
inline I lsum(int e){return e*L5+(2-e)*L6;}

// Differential arithmetic for the local Hessian. Derivatives w.r.t. r and a.
struct Dual {
    I v,r,a;
    Dual(I v0,I dr=0,I da=0):v(v0),r(dr),a(da){}
    Dual(double x):v(x){}
};
inline Dual operator+(Dual x,Dual y){return {x.v+y.v,x.r+y.r,x.a+y.a};}
inline Dual operator-(Dual x,Dual y){return {x.v-y.v,x.r-y.r,x.a-y.a};}
inline Dual operator*(Dual x,Dual y){
    return {x.v*y.v,x.r*y.v+x.v*y.r,x.a*y.v+x.v*y.a};
}
inline Dual operator/(Dual x,Dual y){
    I v=x.v/y.v;
    return {v,(x.r-v*y.r)/y.v,(x.a-v*y.a)/y.v};
}
template<class T> struct Gradient {T r,a;};
// Derivatives of T(h) q/D - L arg(1+h exp(2ia)), h=r^2.
// T(h) = h Q(h). L is the sum of the two endpoint multipliers.
template<class T> Gradient<T> gradient(T r,T p,T q,T L){
    T h=r*r, D=1+2*h*p+h*h;
    T Q=2*(1+h)/(3*(1-h)), T0=h*Q;
    T Tp=2*(2/((1-h)*(1-h))-1)/3;
    return {2*r*q/D*(Tp-L-2*T0*(p+h)/D),
            2*h/D*((Q-L)*p+2*T0*q*q/D-h*L)};
}

struct Side {
    I theta,s;
};
// Intended for point enclosures and the small local box only.
inline Side parameters(I r,Trig w){
    I h=sqr(r),p=twice(w).c;
    I a=2*r/root(1+2*h*p+sqr(h));
    return {meet(2*atan_point(a*w.s),I(0,2)), a*(1+h)/(1-h)*w.c};
}
struct Chain { Gradient<I> theta,s; };
inline Chain chain(I r,Trig w){
    I h=sqr(r),p=meet(twice(w).c,I(-1,1)),D=1+2*h*p+sqr(h);
    I a=inv(root(D)), u=(1+h)/(1-h);
    return {{4*w.s*a/u, 4*r*w.c*a},
            {2*u*w.c*a*(1+4*h/(1-sqr(h))-2*h*(p+h)/D),
             -2*r*(1-sqr(h))*w.s*a/D}};
}

// A symmetric prism coordinate has half widths dr, da. 'v' is an interval
// at its centre. 'r' and 'a' enclose partials over the entire box.
struct Piece { I v; I r,a; };
struct Terms { Piece by_edge[3]; };

inline Terms enclose(I r,I mid,I dr,Trig w,Trig wm,I da){
    I h=sqr(mid);
    Trig z=twice(wm);
    I D=1+2*h*z.c+sqr(h);
    I delta=atan_small(h*z.s/(1+h*z.c));
    I vol=2*h*(1+h)*z.s/(3*(1-h)*D);
    Side f=parameters(mid,wm);
    Chain d=chain(r,w);
    // Mean-value ranges enclose all possible table arguments. The true
    // theta is at most 2 R <= 4 r < 2 and |s| <= tan R < 2 over the chosen domain.
    auto varying=[&](I v,Gradient<I> g){
        return v+sym((dr*g.r).mag())+sym((da*g.a).mag());
    };
    I th=meet(varying(f.theta,d.theta),I(0,2));
    I s=meet(varying(f.s,d.s),I(-2,2));
    auto [q,p]=twice(w);
    p=meet(p,I(-1,1));
    q=meet(q,I(-1,1));
    Terms out;
    for(int e=0;e<=2;e++){
        I L=lsum(e);
        I val=vol-L*delta-coupling(e,f.theta,f.s);
        auto g=gradient(r,p,q,L);
        Partial b=slopes(e,th,s);
        out.by_edge[e]={val,g.r-b.theta*d.theta.r-b.s*d.s.r,
                              g.a-b.theta*d.theta.a-b.s*d.s.a};
    }
    return out;
}
