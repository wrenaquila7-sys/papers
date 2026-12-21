struct CapCheck{
 I U,W,Up,Wp,Upp;
 // Unmultiplied U=(y-r)^2*U, derivatives: U'=(y-r)*Up, W'=(y-r)*Wp
 CapCheck(const Model&m,I r,I y,int n){
    I d=nz(y-r),q=m.q(y),z=m.t/(2*sq(q)),f=b*root(y)/q,g=inv(y*root(y)*q);
    I h=inv(y-1),Z=h/q,L=z-h;
    I J,Jp;
    // interval integration over diagonal and off-diagonal square cells
    I partial;
    for(int i=0;i<n;i++){
       I u=I(i,i+1)/n,t=r+u*d,qt=m.q(t);
       I ff=b*root(t)/qt/n;
       J=J+(partial+ff/2)/(t*root(t)*qt)/n;
       partial=partial+ff;
    }
    Jp=partial*g;
    U=J*Z;W=U*h;
    Up=Z*(Jp+d*J*L);
    Wp=h*(Up-h*d*U);
    Upp=Z*(f*g+d*Jp*(z-b/y+2*L)+sq(d)*J*(sq(L)+2*sq(z)+sq(h)));
 }
};
void capchecks(const Model &m){
 auto before=calls;
 auto test=[&](array<I,2>x,bool pr){
    bool c=m.cross;
    I r=x[0], y=x[1];
    if(r.l>y.h)return -1;
    r.h=min(y.h,r.h); y.l=max(y.l,r.l);
    I d=nz(y-r);
    // desired K derivative sign, for R1. derivative Wc/q adjustment.
    auto yes=[&](int n){
       CapCheck a(m,r,y,n);
       I L=m.t/(2*sq(m.q(y)));
       I e1=a.Wp-a.W;
       I e2=a.Wp-d*a.W*L;
       if(pr)cerr<<"CAP "<<a.Upp<<" "<<e1<<" "<<e2<<" "<<a.W<<" "<<a.Up<<"\n";
       if(!(e1.pos()&&e2.pos()&&a.Upp.pos()))return false;
       if(c){
          // Uncorrected fraction 1-alpha <= .28 of H0'/q, for partial alpha
          if(r.l<=1.325001 && y.h>=::a.l){
             I k=y/b,x=root(k),v=root(y);
             V E=m.pre(v,0,false),D=m.pre(v,1,false);
             I M=Pre(m,x,E+D*(-I(dn(.600),up(.65)))).hp;
             if(!((1-minAlpha)*imin(0,M)+(1-edgeShare)*midL*d*e2*k*x).pos())return false;
          }
          // min normalizing L for all large radii
          if(r.h>=1.3333333333&&(highL*a.Upp-capCurve).l<0)return false;
          if(r.l<1.3333333334 && (midL*a.Upp-midCurv).l<0)return false;
          if(r.l<1.3333333334 && y.l<1.3333333334 && (midL*a.Upp-leftCurv).l<0)return false;
       }
       return true;
    };
    if(yes(4)||(x[0].width()<.003&&yes(16))||(x[0].width()<.0005&&yes(96)))return -1;
    return x[0].width()>x[1].width()?0:1;
 };
 divide<2>({I(m.cross?1.3029999:1.3333333333,1.5),I(m.cross?1.3029999:1.3333333333,1.5)},test);
 cout<<"cap "<<m.cross<<" "<<calls-before<<endl;
}
