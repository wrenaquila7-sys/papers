// Strict convexity on a convex set (a0+a1+a2 = pi). The local certificate
// uses the same radius and angles as the global computation.
#pragma once
inline void show(const char *key,I x){
    std::printf("  %-19s [%a,%a]   approx. [%.11g,%.11g]\n",key,x.l,x.h,x.l,x.h);
}
// All endpoints exactly dyadic.
const I near_r(821*0x1p-12,823*0x1p-12);
const I near_A(1208*0x1p-10,1211*0x1p-10);
const I near_B(1002*0x1p-10,1006*0x1p-10);

struct Hessian { I rr,ra,aa; };
inline Hessian local_side(int e,I angles,I target_t,I target_s,I cosR){
    REQUIRE(0<angles.l && angles.h<PI.l*0.5);
    Trig left=trig_point(angles.l), right=trig_point(angles.h);
    // At T0 the planar angles are acute, tan(a)=t/(s cos R).
    REQUIRE((cosR*target_s*left.s-target_t*left.c).h<0);
    REQUIRE((cosR*target_s*right.s-target_t*right.c).l>0);
    Trig w={hull(left.s,right.s),hull(left.c,right.c)};
    Side f=parameters(near_r,w);
    show("theta",f.theta); show("s",f.s);
    REQUIRE(coupling(e,f.theta,f.s).mag()==0);
    Trig z=twice(w);
    Dual r(near_r,1,0),p(z.c,0,-2*z.s),q(z.s,0,2*z.c);
    auto g=gradient(r,p,q,Dual(lsum(e)));
    return {g.r.r,meet(g.r.a,g.a.r),g.a.a};
}

inline void local_proof(){
    std::puts("Local box for k=1");
    show("tan(R/2)",near_r); show("angle 0",near_A); show("angles 1,2",near_B);
    I tanR=root(sqr(TA)+sqr(SA)),secR=root(1+sqr(tanR));
    REQUIRE((tanR/(1+secR)).inside(near_r));
    Hessian a=local_side(0,near_A,TA,SA,1/secR);
    Hessian b=local_side(1,near_B,TB,SB,1/secR);
    // Variables (r,a0,d), with a1=(pi-a0)/2+d, a2=(pi-a0)/2-d.
    // b contains either of the last two contributions, independently.
    I rr=a.rr+2*b.rr, rp=a.ra-b.ra, rd=b.ra-b.ra;
    I pp=a.aa+0.5*b.aa, pd=0.5*(b.aa-b.aa), dd=2*b.aa;
    show("rr",rr); show("rp",rp); show("rd",rd);
    show("pp",pp); show("pd",pd); show("dd",dd);
    // Certify a quantitative Hessian floor in these three coordinates.
    std::puts("  testing H - (1/512) I");
    rr=rr-0x1p-9;
    pp=pp-0x1p-9;
    dd=dd-0x1p-9;
    show("first pivot",rr);
    REQUIRE(rr.l>0);
    I pp2=pp-sqr(rp)/rr, pd2=pd-rp*rd/rr, dd2=dd-sqr(rd)/rr;
    REQUIRE(pp2.l>0);
    I dd3=dd2-sqr(pd2)/pp2;
    show("second pivot",pp2); show("third pivot",dd3);
    REQUIRE(dd3.l>0);
    std::puts("T0 inside, couplings zero, Hessian positive definite");
}
