#include "aff.h"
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
        I t=part(j,ntau)/30;Base p(t,1.6);
        for(int i=0;i<nv;i++){
            I x=part(i,nv)*1.56;
            I m=p.mn(p.M[0],x),z=p.mn(p.M[1],x);
            I mx=p.slope(p.M[0],x),zx=p.slope(p.M[1],x);
            I mxx=((1-t)*m+(1+t)*x*mx)/(1-t*x*x);
            I zxx=(z+(1+2*t)*x*zx)/(1-t*x*x);
            summary.add("m",m,.49,1.31);summary.add("M10",z,.49,1.31);
            summary.add("mx",mx,-1.1,0);summary.add("zx",zx,-1.1,0);summary.add("mxx",mxx,0,2);
            I h=inv((1-t)*m); // h/r
            I Z=z/m;
            I Zx=zx/m-Z*mx/m, Zxx=(zxx-Z*mxx-2*Zx*mx)/m;
            I l1=-h*mx/m-Z-x*Zx; // l_u
            I l2=h*(2*mx*mx/m-mxx)/m-2*Zx-x*Zxx;
            summary.add("ell_u",l1,-.6,.02);
            for(int ir=0;ir<8;ir++){
                I r=(141+part(ir,8)*59)/100,K=r*r,A=(K-1)/(1-t),u=A/r;
                if(u.hi()<x.lo())continue;
                // along T -> x=UT
                I zp=Zx*u;
                I a=Z+x*Zx-(1-t)*l1*A;
                I b=u*(2*Zx+x*Zxx-(1-t)*l2*A);
                // ratio (d/du m_1)/z
                I d1=(box(0,1)*Zx/r-(1-t)*l1)/Z;
                I d2=((Zx+x*Zxx)/r-(1-t)*l2*u-d1*zp)/Z;
                summary.add("m1'",a,.80,2.5);summary.add("m1''",b,-3.5,3.5);
                summary.add("d1",d1,-.38,.38);summary.add("d2",d2,-1.14,1.14);
            }
        }
    }
}
#include "center.h"
int cnt=0,deep=0,limit=6;
void center_checks(int ir,int nr,int jt,int nt,int depth){
    Root p(part(jt,nt)/30,(141+part(ir,nr)*59)/100);
    Aff x=p.x,r=p.r,t=p.t,K=p.K,m=p.m,m1=p.m1,h=p.h;
    Aff dm=((1-t)*x*m-1)/(1-t*x*x);
    Aff dm1=(x*m1-1)/(1-t*x*x);
    Aff dh=-h*dm/m;
    Aff dp=1-r/m*(m1+x*dm1-x*m1*dm/m)/dh;
    Aff Q=-K*h*dp;
    Aff f0=p.q.L*p.g/m;
    Aff beta=f0*(1/(m*(1-t*x*x)))/dh/(1-K*dp);
    Q*=beta;
    I a=p.T.range(),b=p.l.range(),d=dp.range(),be=beta.range(),q=Q.range(),f=f0.range();
    I de=p.delta().range();
    ++cnt;
    deep=max(deep,depth);
    if((a.lo()<.83||a.hi()>.96||b.lo()<.83||b.hi()>.96||d.lo()<-.45||be.lo()<.61||be.hi()>.75||q.lo()<.75||de.hi()>.098||f.hi()>1.01)&&depth<limit){
        for(int k=0;k<2;k++)
            if(depth%2==0)center_checks(ir*2+k,nr*2,jt,nt,depth+1);
            else center_checks(ir,nr,2*jt+k,nt*2,depth+1);
        return;
    }
    summary.add("T0",a,.83,.96);summary.add("l0",b,.83,.96);summary.add("dl/dh",d,-.45,0);summary.add("beta",be,.61,.75);
    summary.add("Q",q,.75,1.e4);summary.add("delta",de,-1e4,.098);summary.add("f0",f,.94,1.01);
}
int main(int argc,char**argv){
    int nr=argc>1?atoi(argv[1]):160,nt=argc>2?atoi(argv[2]):24;
    int stride=argc>3?atoi(argv[3]):1;
    limit=argc>4?atoi(argv[4]):6;
    base_checks(160,800);
    for(int ir=nr-1;ir>=0;ir-=stride)for(int jt=nt-1;jt>=0;jt-=stride)center_checks(ir,nr,jt,nt,0);
    summary.print();
    printf("cells %d depth %d stride %d\n",cnt,deep,stride);
    puts(summary.ok?(stride>1?"SAMPLE PASS":"PASS"):"REFUSED");
    return !summary.ok;
}
