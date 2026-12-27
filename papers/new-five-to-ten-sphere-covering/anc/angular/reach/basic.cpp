#include "fixed.h"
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
void scheck(string s,Aff v,double a,double c){summary.add(s,v.range(),a,c);}
void base_checks(int ntau,int nv){
    // M and derivatives, E(S-Y)=T z - (1-t) l
    for(int j=0;j<ntau;j++){
        I t0=part(j,ntau)/35; Aff t=ay(t0); const Fixed& p=get(t0);
        for(int i=0;i<nv;i++){
            Aff x=az(part(i,nv)*(I(211)/100));
            Aff m=p.eval(0,x),z=p.eval(1,x);
            Aff mx=((1-t)*x*m-1)/(1-t*x*x),zx=(x*z-1)/(1-t*x*x);
            Aff mxx=((1-t)*m+(1+t)*x*mx)/(1-t*x*x);
            Aff zxx=(z+(1+2*t)*x*zx)/(1-t*x*x);
            scheck("m",m,.38,1.31);scheck("M10",z,.38,1.31);
            scheck("mx",mx,-1.1,0);scheck("zx",zx,-1.1,0);scheck("mxx",mxx,0,2);
            Aff h=inv((1-t)*m); // h/r
            Aff Z=z/m;
            Aff Zx=zx/m-Z*mx/m, Zxx=(zxx-Z*mxx-2*Zx*mx)/m;
            Aff l1=-h*mx/m-Z-x*Zx; // l_u
            Aff l2=h*(2*mx*mx/m-mxx)/m-2*Zx-x*Zxx;
            scheck("ell_u",l1,-.4,.02);
            for(int ir=0;ir<8;ir++){
                Aff r=ax((200+part(ir,8)*45)/100),K=r*r,A=(K-1)/(1-t),u=A/r;
                if(u.range().hi()<x.range().lo())continue;
                // along T -> x=UT
                Aff zp=Zx*u;
                Aff a=Z+x*Zx-(1-t)*l1*A;
                Aff b=u*(2*Zx+x*Zxx-(1-t)*l2*A);
                // ratio (d/du m_1)/z
                Aff d1=(I(0.5,0.5)*Zx/r-(1-t)*l1)/Z;
                Aff d2=((Zx+x*Zxx)/r-(1-t)*l2*u-d1*zp)/Z;
                scheck("m1'",a,1.38,3.1);scheck("m1''",b,-2.4,2.4);
                scheck("d1",d1,-.37,.37);scheck("d2",d2,-.46,.46);
            }
        }
    }
}
#include "shiftcenter.h"
int cnt=0,deep=0,limit=6;
void center_checks(int ir,int nr,int jt,int nt,int depth){
    Root p(part(jt,nt)/35,(200+part(ir,nr)*45)/100);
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
    if((a.lo()<.87||a.hi()>.96||b.lo()<.87||b.hi()>.96||d.lo()<-.26||be.lo()<.55||be.hi()>.78||q.lo()<1.4||de.hi()>.158||f.hi()>1.01)&&depth<limit){
        for(int k=0;k<2;k++)
            if(depth%2==0)center_checks(ir*2+k,nr*2,jt,nt,depth+1);
            else center_checks(ir,nr,2*jt+k,nt*2,depth+1);
        return;
    }
    summary.add("T0",a,.916,.945);summary.add("l0",b,.87,.96);summary.add("dl/dh",d,-.26,0);summary.add("beta",be,.55,.78);
    summary.add("Q",q,1.4,1.e4);summary.add("delta",de,-1e4,.158);summary.add("f0",f,.94,1.01);
}
int main(int argc,char**argv){
    int nr=argc>1?atoi(argv[1]):160,nt=argc>2?atoi(argv[2]):24;
    int stride=argc>3?atoi(argv[3]):1;
    limit=argc>4?atoi(argv[4]):6;
    base_checks(40,300);
    for(int ir=nr-1;ir>=0;ir-=stride)for(int jt=nt-1;jt>=0;jt-=stride)center_checks(ir,nr,jt,nt,0);
    summary.print();
    printf("cells %d depth %d stride %d\n",cnt,deep,stride);
    puts(summary.ok?(stride>1?"SAMPLE PASS":"PASS"):"REFUSED");
    return !summary.ok;
}
