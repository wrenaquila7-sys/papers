// One declaration per line for the rationals also used in identities.py.
const I a=I(4)/3;
const I b=I(3)/2;
const I capCurve=I(49)/50;
const I aLoss=I(29)/20;
const I bLoss=I(73)/50;
const I cLoss=I(16)/5;
const I integralA=I(1)/15;
const I integralB=I(2)/45;
const I taylorMass=I(1)/2;
const I meanFloor=I(63)/100;
const I marginFloor=I(5)/8;
const I z120=I(103)/8192;

// The edge correction and the curvature bound have different roles.
const I edgeShare=I(49)/50;
const I reserveB=I(133)/100, capTop=I(13)/10, lowerA=I(6)/5;
const I highL=I(103)/1000, midL=I(123)/50, midCurv=23, leftCurv=36;
const I hSlope=I(27)/100, hIntercept=I(600999)/1000000;
const I trimH=I(301)/500, dbLimit=I(17)/4;
const I w8=I(99)/50, w120=I(31)/50, r8=I(1303)/1000;
const I slope8=I(101)/10, intercept8=I(31)/100;
const I slope120=4, intercept120=I(7)/100;
const I minAlpha=I(18)/25;

// For s in [y,b] write z=(s-y)/(b-y). If R>=a then
// 1-v^2=(s-R)/(s-a) >= (b-R)*z/(b-a).
// The two integrals after division by (b-y)^2 use weights z and 1/b.
// The antiderivative in B' is bounded below by 2*(1-v^2)^2/15.
// Its excess is v^2*(1-v)^2*(3*v+4)/15.
void terminal_tangent(){
    const I gap=b-a;
    const I fromA=integralA*capCurve/sq(gap);   // int z^2 dz / 5
    const I fromB=integralB*a*capCurve/sq(gap); // 2a/15 int z^2 dz
    const I meanB=fromB-bLoss;
    const I margin=fromA-taylorMass*aLoss+meanB/b-cLoss/sq(b);
    assert(meanB.pos() && margin.pos());
    assert((meanB-meanFloor).pos() && (margin-marginFloor).pos());
    cout<<"terminal tangent PASS: mean B' > 63/100, margin > 5/8"<<endl;
}

void elementary(){
    terminal_tangent();
    const I gap=b-a;
    assert(gap.pos() && (a-r8).pos() && (r8-1).pos());
    // y<=b, min(R,a)>=r8, Lq<=1, y>=R in the active interval.
    assert((4*(b-1)-9*(b-r8)).pos());   // J_c >= 0
    assert((a-4*(gap+3*(a-r8))).pos()); // B_c >= 6 A_c
    assert((inv(b-r8)-inv(r8)-1).pos()); // H'_c/q >= W_c/y
    assert((edgeShare).pos() && (1-edgeShare).pos());
    assert((minAlpha).pos() && (1-minAlpha).pos());
    // R_3 below R and on [a,b] for R<a
    assert((3-reserveB).pos() && (3-lowerA*b-cLoss*gap/b).pos());
    I mB=midCurv*2*a/15-bLoss;
    assert(mB.pos() && ((midCurv/5-aLoss)/2+mB/b-cLoss/sq(b)).pos());
    // Mode 0: B'_c pays for the shortened h range even at the knot.
    const I hSlack=I(1)/1000;
    assert((trimH-hIntercept-hSlack).pos());
    const I leading=capCurve*(2*a/15)/sq(sq(gap));
    assert(leading.pos() && (4*leading*dbLimit*hSlack-sq(dbLimit*hSlope)).pos());
    // Exceptional triangle region and the continuation
    assert((.9-minAlpha).pos() && (1-I(.9)).pos());
    assert((slope8-w8/(b-r8)).pos());
    assert((intercept8-w8*(a-r8)/(b-r8)).pos());
    assert((slope120-w120/gap).pos() && intercept120.pos());
    assert((I(.84)-I(5)/6).pos());
    assert((mu0-2*l0*root(b/3)).pos());
    assert((3-I(15)/4*I(.79)).pos());
    // Padding at branch boundaries and the two overlaps with the lens proof
    I x=root(a/b);
    assert((x-.9428).pos() && (.94281-x).pos() && (b*sq(I(.933))-r8).pos());
    assert((I(222)/1024-I(21)/100).pos());
    assert((z120-2*((3-root(5))/8)*I(6)/100).pos());
    assert((5/b-I(5)/2).pos());
    cout<<"elementary PASS"<<endl;
}
