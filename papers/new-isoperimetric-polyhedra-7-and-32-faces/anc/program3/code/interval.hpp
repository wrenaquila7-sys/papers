// Binary64 interval kernel for x86-64. Start it before doing any interval work.
// Default proof kernel: only four instructions round proof bounds.
// One rounding mode throughout. Inline asm also prevents folding and contraction.
#pragma once
#include <algorithm>
#include <bit>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <xmmintrin.h>

#define REQUIRE(test) do { if (!(test)) { \
    std::fprintf(stderr, "aborted at %s:%d, %s\n", __FILE__, __LINE__, #test); \
    std::exit(2); } } while (0)
static_assert(sizeof(double)==8 && std::numeric_limits<double>::is_iec559 &&
              std::numeric_limits<double>::digits==53);
#ifdef PADDED
// Optional cross-check with nearest rounding, separate square root bounds,
// and one adjacent binary64 value of padding in the outward direction.
inline void audit_mode(){
    REQUIRE(std::fegetround()==FE_TONEAREST);
    REQUIRE((_mm_getcsr() & (_MM_ROUND_MASK | (1u<<15) | (1u<<6)))==_MM_ROUND_NEAREST);
    REQUIRE(!std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW));
}
inline void begin_intervals(){
    REQUIRE(std::fesetround(FE_TONEAREST)==0);
    REQUIRE(std::feclearexcept(FE_ALL_EXCEPT)==0);
    audit_mode();
}
inline double succ(double x){return std::nextafter(x,INFINITY);}
inline double add_up(double a,double b){return a==-b ? 0 : succ(a+b);}
inline double mul_up(double a,double b){return (a==0 || b==0) ? 0 : succ(a*b);}
inline double div_up(double a,double b){REQUIRE(b!=0); return a==0 ? 0 : succ(a/b);}
inline double sqrt_up(double a){return a==0 ? 0 : succ(std::sqrt(a));}
inline double sqrt_dn(double a){
    REQUIRE(a>=0);
    return std::nextafter(std::sqrt(a),0);
}
#else
inline void audit_mode(){
    REQUIRE(std::fegetround()==FE_UPWARD);
    unsigned csr=_mm_getcsr();
    REQUIRE((csr & (_MM_ROUND_MASK | (1u<<15) | (1u<<6)))==_MM_ROUND_UP);
    REQUIRE(!std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW));
}
inline void begin_intervals(){
    REQUIRE(std::fesetround(FE_UPWARD)==0);
    REQUIRE(std::feclearexcept(FE_ALL_EXCEPT)==0);
    audit_mode();
}
inline double add_up(double a, double b){
    asm volatile("addsd %1,%0" : "+x"(a) : "x"(b));
    return a;
}
inline double mul_up(double a, double b){
    asm volatile("mulsd %1,%0" : "+x"(a) : "x"(b));
    return a;
}
inline double div_up(double a, double b){
    asm volatile("divsd %1,%0" : "+x"(a) : "x"(b));
    return a;
}
inline double sqrt_up(double a){
    asm volatile("sqrtsd %1,%0" : "=x"(a) : "x"(a));
    return a;
}
inline double sqrt_dn(double a){
    REQUIRE(a>=0);
    if(a==0) return 0;
    return std::bit_cast<double>(std::bit_cast<uint64_t>(sqrt_up(a))-1);
}

#endif
inline double add_dn(double a,double b){ return -add_up(-a,-b); }
inline double mul_dn(double a,double b){ return -mul_up(-a,b); }
inline double div_dn(double a,double b){ return -div_up(-a,b); }

struct I {
    double l,h;
    I():l(0),h(0){}
    I(double x):l(x),h(x){}
    I(double a,double b):l(a),h(b){ REQUIRE(a<=b); }
    bool inside(I b) const {return l>=b.l && h<=b.h;}
    double mag() const {return std::max(-l,h);}
};
inline I hull(I a,I b){return {std::min(a.l,b.l),std::max(a.h,b.h)};}
inline I meet(I a,I b){return {std::max(a.l,b.l),std::min(a.h,b.h)};}
inline I operator-(I a){return {-a.h,-a.l};}
inline I operator+(I a,I b){return {add_dn(a.l,b.l),add_up(a.h,b.h)};}
inline I operator-(I a,I b){return a+(-b);}
inline I operator*(I a,I b){
    if(a.l>=0) {
        if(b.l>=0) return {mul_dn(a.l,b.l),mul_up(a.h,b.h)};
        if(b.h<=0) return {mul_dn(a.h,b.l),mul_up(a.l,b.h)};
        return {mul_dn(a.h,b.l),mul_up(a.h,b.h)};
    }
    if(a.h<=0) return -((-a)*b);
    if(b.l>=0) return {mul_dn(a.l,b.h),mul_up(a.h,b.h)};
    if(b.h<=0) return {mul_dn(a.h,b.l),mul_up(a.l,b.l)};
    return {std::min(mul_dn(a.l,b.h),mul_dn(a.h,b.l)),
            std::max(mul_up(a.l,b.l),mul_up(a.h,b.h))};
}
inline I inv(I b){
    REQUIRE(b.l>0 || b.h<0);
    return {div_dn(1,b.h),div_up(1,b.l)};
}
inline I operator/(I a,I b){return a*inv(b);}
inline I sqr(I a){
    double x=std::max({a.l,-a.h,0.0});
    return {mul_dn(x,x),mul_up(a.mag(),a.mag())};
}
inline I root(I a){return {sqrt_dn(a.l),sqrt_up(a.h)};}
inline I sym(double h){return {-h,h};}
inline I abs_i(I a){return {std::max({a.l,-a.h,0.0}),a.mag()};}

// arctan via alternating series through x^27, omitted term <= (1/4)^29/29.
inline I atan_small(I x){
    REQUIRE(x.mag()<=0.25);
    I z=-sqr(x), p;
    for(int k=27;k>0;k-=2) p=inv(I(k))+z*p;
    return x*p+sym(0x1p-62);
}
// Used for side lengths at a point. Reduce twice by tan(angle/2).
inline I atan_point(I t){
    for(int j=0;j<2;j++) t=t/(1+root(1+sqr(t)));
    return 4*atan_small(t);
}

struct Trig { I s,c; };
// Taylor through degrees 25 and 24, using recurrence for factorials.
// For |x|<=2 the Lagrange errors <= 2^26/26!, 2^25/25! are both < 2^-58.
inline Trig trig_point(I x){
    REQUIRE(x.mag()<=2);
    I z=-sqr(x),s=1,c=1;
    for(int k=24;k>=2;k-=2){
        s=1+z*s/(k*(k+1));
        c=1+z*c/(k*(k-1));
    }
    return {x*s+sym(0x1p-58),c+sym(0x1p-58)};
}
