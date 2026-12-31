// Supporting tests only. See tests.py for the exact rational and high
// precision numerical references used for the output rows below.
#include "interval.hpp"
#include "frozen.hpp"
#include "tables.hpp"
#include "shape.hpp"
#include <random>

static void emit(I a){std::printf(" %a %a",a.l,a.h);}
static void endrow(){std::puts("");}

static void test_tables(){
    int total=0;
    for(int i=0;i<NX-1;i++) for(int j=0;j<NY-1;j++)
    for(int e=0;e<3;e++) for(int sign: {-1,1}){
        // The artificial outer strip is constant. Test it through 2.
        int dx=X[i+1]-X[i],dy=Y[j+1]-Y[j];
        int rx=std::min(X[i+1],200),ry=std::min(Y[j+1],200);
        I x=I(X[i],rx)/100,y=sign*I(Y[j],ry)/100;
        I values=coupling(e,x,y);
        Partial deriv=slopes(e,x,y);
        for(int a=0;a<2;a++) for(int b=0;b<2;b++){
            I f=sign*node_val(e,i+a,j+b);
            I corner=coupling(e,I(a?rx:X[i])/100,sign*I(b?ry:Y[j])/100);
            REQUIRE(f.inside(values) && f.inside(corner));
            I gx=100*sign*(node_val(e,i+1,j+b)-node_val(e,i,j+b));
            I gy=100*(node_val(e,i+a,j+1)-node_val(e,i+a,j));
            REQUIRE(gx.inside(dx*deriv.theta) && gy.inside(dy*deriv.s));
        }
        I mx=I(X[i]+rx)/200,my=sign*I(Y[j]+ry)/200;
        I reference=0.25*sign*(node_val(e,i,j)+node_val(e,i+1,j)
                              +node_val(e,i,j+1)+node_val(e,i+1,j+1));
        REQUIRE(reference.inside(coupling(e,mx,my)));
        if(j==0){
            I crossing=coupling(e,x,sym(y.mag()));
            REQUIRE(reference.inside(crossing) && (-reference).inside(crossing));
        }
        total++;
    }
    std::fprintf(stderr,"%d signed table cells, corners, centres and slope ranges OK\n",total);
}

static void arithmetic(double a,double b,double c,double d){
    I x=hull(a,b), y=hull(c,d);
    REQUIRE(y.h<0 || y.l>0);
    std::printf("arith");
    emit(x); emit(y); emit(x+y); emit(x-y); emit(x*y); emit(x/y);
    emit(sqr(x)); emit(root(abs_i(x)));
    emit({div_dn(x.l,y.l),div_up(x.l,y.l)});
    endrow();
}

int main(){
    begin_intervals();
    test_tables();
    std::mt19937_64 rng(321260);
    auto random_double=[&](){
        // Binary exponents in [-300,300], allowing safe products and quotients.
        uint64_t bits=(rng()&0x800fffffffffffffULL) | ((723+rng()%601)<<52);
        return std::bit_cast<double>(bits);
    };
    for(int i=0;i<3500;i++){
        double a=random_double(), b=random_double(), c=random_double(), d=random_double();
        arithmetic(a,i%3 ? b : a,c,i%3 ? std::copysign(d,c) : c);
    }
    for(double v:{0.,0x1p-1074,0x1p-1022,0x1p-1000,0x1p-53,1.,3.,0x1p510})
      for(double w:{-3.,-1.,-0.5,0.5,1.,3.}){
        arithmetic(-v,v,w,w);
        arithmetic(v,v,w,w);
        arithmetic(-v,-v,w,w);
      }
    for(int i=-256;i<=256;i++){
        I t=i*0x1p-8;
        Trig w=trig_point(2*t);
        std::printf("trig"); emit(t); emit(w.s); emit(w.c);
        emit(atan_small(t*0.25)); emit(atan_point(t));
        endrow();
    }
    // Point tests of the side formulas and both partials, followed by a
    // comparison on genuine triangles with direct 3-D geometry in tests.py.
    const int N=2048;
    for(int z=0;z<200;z++){
        int a=1+rng()%(N-2), b=1+rng()%(N-a-1), c=N-a-b;
        I r=(1+rng()%850)*0x1p-11;
        if(z%4==0) r=R_CUT;
        if(z%7==0) {a=N/2; b=100; c=N-a-b;}
        std::printf("tri %d %d %d %d",N,a,b,c); emit(r);
        Terms side[3];
        int idx[3]={a,b,c};
        for(int i=0;i<3;i++){
            Trig w=endpoint(idx[i],N);
            side[i]=enclose(r,r,0,w,w,0);
            Side f=parameters(r,w);
            emit(f.theta); emit(f.s);
            Chain d=chain(r,w);
            emit(d.theta.r); emit(d.theta.a); emit(d.s.r); emit(d.s.a);
            for(int e=0;e<3;e++){
                Piece p=side[i].by_edge[e];
                emit(p.v); emit(p.r); emit(p.a);
            }
        }
        endrow();
    }
    audit_mode();
}
