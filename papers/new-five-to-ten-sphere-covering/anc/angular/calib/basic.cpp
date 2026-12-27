#include "core.h"
#include <map>
#include <string>
using namespace std;
struct Summary{
    map<string,pair<double,double>> b;
    bool ok=true;
    void add(string s,I x,double a,double c){
        assert(isfinite(x.m)&&isfinite(x.r));
        bool fail=x.lo()<=a||x.hi()>=c;
        if(fail)s="!"+s,ok=false;
        if(!b.count(s))b[s]={x.lo(),x.hi()};
        auto &u=b[s];
        u.first=min(u.first,x.lo());u.second=max(u.second,x.hi());
    }
    void print(){for(auto &x:b)printf("%s [%.10g, %.10g]\n",x.first.c_str(),x.second.first,x.second.second);}
} summary;
void base_checks(int ntau,int nv){
    // M and derivatives, E(S-Y)=T z - (1-t) l
    for(int j=0;j<ntau;j++){
        I t=part(j,ntau)/30;Base p(t,1);
        for(int i=0;i<nv;i++){
            I x=part(i,nv)*.74;
            I m=p.mn(p.M[0],x),z=p.mn(p.M[1],x);
            I mx=p.slope(p.M[0],x),zx=p.slope(p.M[1],x);
            I mxx=((1-t)*m+(1+t)*x*mx)/(1-t*x*x);
            I zxx=(z+(1+2*t)*x*zx)/(1-t*x*x);
            summary.add("m",m,.65,1.31);summary.add("M10",z,.65,1.31);
            summary.add("mx",mx,-1.1,0);summary.add("zx",zx,-1.1,0);summary.add("mxx",mxx,0,2);
            I h=inv((1-t)*m); // h/r
            I Z=z/m;
            I Zx=zx/m-Z*mx/m, Zxx=(zxx-Z*mxx-2*Zx*mx)/m;
            I l1=-h*mx/m-Z-x*Zx; // l_u
            I l2=h*(2*mx*mx/m-mxx)/m-2*Zx-x*Zxx;
            summary.add("ell_u",l1,-.6,-.05);
            for(int ir=0;ir<8;ir++){
                I r=1+part(ir,8)*83/200,K=r*r,A=(K-1)/(1-t),u=A/r;
                if(u.hi()<x.lo())continue;
                // along T -> x=UT
                I zp=Zx*u;
                I a=Z+x*Zx-(1-t)*l1*A;
                I b=u*(2*Zx+x*Zxx-(1-t)*l2*A);
                // ratio (d/du m_1)/z
                I d1=(box(0,1)*Zx/r-(1-t)*l1)/Z;
                I d2=((Zx+x*Zxx)/r-(1-t)*l2*u-d1*zp)/Z;
                summary.add("m1'",a,.7,2);summary.add("m1''",b,-1.6,1.6);
                summary.add("d1",d1,-1.5,1.5);summary.add("d2",d2,-3,3);
            }
        }
    }
}
int cnt=0,deep=0,misses=0,leaf_misses=0;
void center_checks(int ir,int nr,int jt,int nt,int depth){
    I t=part(jt,nt)/30,r=1+part(ir,nr)*83/200;
    Base p(t,r);
    Center c(p);
    I a=c.T,b=c.l,d=c.dp,be=c.beta,Q=c.Q;
    I de=c.delta(p);
    if(c.x.lo()<0 && c.x.hi()>=0) assert(c.g.lo()<=1. && 1.<=c.g.hi());
    // Only for the regression test. The bounds above use the minimum at zero.
    bool miss=false;
    if(ir==0 && c.x.lo()<0 && c.x.hi()>=0){
        I ends=hull(p.eval(p.G,c.x.lo()),p.eval(p.G,c.x.hi()));
        miss=ends.lo()>1.;
        if(miss)++misses;
    }
    ++cnt;
    deep=max(deep,depth);
    if((a.lo()<.76||a.hi()>.91||b.lo()<.79||b.hi()>.9||d.lo()<-.62||be.lo()<.65||be.hi()>.85||Q.lo()<.25||de.hi()>.029||c.f0.hi()>1.01)&&depth<12){
        for(int k=0;k<2;k++)
            if(depth%2==0)center_checks(ir*2+k,nr*2,jt,nt,depth+1);
            else center_checks(ir,nr,2*jt+k,nt*2,depth+1);
        return;
    }
    if(miss)++leaf_misses;
    summary.add("T0",a,.76,.91);summary.add("l0",b,.79,.90);summary.add("dl/dh",d,-.62,0);summary.add("beta",be,.65,.85);
    summary.add("Q",Q,.25,1.e4);summary.add("delta",de,-1e4,.029);summary.add("f0",c.f0,.98,1.01);
}
int main(int argc,char**argv){
    int nr=argc>1?atoi(argv[1]):80,nt=argc>2?atoi(argv[2]):8;
    base_checks(25,100);
    for(int ir=0;ir<nr;ir++)for(int jt=0;jt<nt;jt++)center_checks(ir,nr,jt,nt,0);
    summary.print();
    printf("control at R = 1, endpoint hull misses the minimum on %d boxes including %d leaves\n",misses,leaf_misses);
    if(nr==80 && nt==8) assert(leaf_misses>0);
    printf("cells %d depth %d\n",cnt,deep);
    puts(summary.ok?"PASS":"REFUSED");
    return !summary.ok;
}
