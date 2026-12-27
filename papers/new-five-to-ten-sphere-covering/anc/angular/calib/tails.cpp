#include "core.h"
static double bad=0.,pos=0.,row=0.,tang=0.,coef=0.;
int cnt=0;
bool check(int i,int nr,int j,int nt,int ns,bool control){
    Base p(part(j,nt)/30,1+part(i,nr)*83/200);Center c(p);
    auto h=p.coe;I t=p.t,r=p.r,K=p.K,A=p.U0;
    I thr=I(14)/100;
    if(control)thr=I(14)/1000;
    I fmin=h.L/(2*p.q[0][0]);
    double b1=std::min(1.1-1e-10,std::max(0.,deriv(h.B,D,c.l).m));
    double maxB=0,minB=1.,maxC=0,maxCp=0;
    bool ok=h.L.lo()>.64;
    for(int k=0;k<ns;k++){
        I s=part(k,ns),H=poly(h.H,D,s),C=poly(h.C,D,s),B=poly(h.B,D,s);
        I Hd=deriv(h.H,D,s),Cd=deriv(h.C,D,s);
        maxB=std::max(maxB,B.hi());minB=std::min(minB,B.lo());
        maxC=std::max(maxC,C.hi());maxCp=std::max(maxCp,Cd.hi());
        double g=(B-b1*(s-c.l)).lo();
        if(g<=.56){ok=false;tang=std::max(tang,.56-g);}
        if(H.lo()<=-.001||C.lo()<=0||H.hi()>=.85||C.hi()>=.95||B.lo()<=0||B.hi()>=.85||Hd.lo()<=-.002||Cd.lo()<=-.002){ok=false;coef++;}
    }
    for(int a1=0;a1<=1;a1++){
        I l=a1/(2*r);
        I W=8*(I(65)/100)*K+l*(1+8*(fmin-I(101)/100));
        if(W.lo()<=0)return false;
        for(int k=0;k<ns;k++){
            I s=part(k,ns),H=poly(h.H,D,s),C=poly(h.C,D,s);
            I jplus=(I(67)/100)*C+l*((I(9)/100)*r*maxC+t*K*maxCp-minB+I(5)/1000);
            I jneg=l*(maxB+I(6)/1000);
            double J=std::max({0.,jplus.hi(),jneg.hi()});
            I U=C.widen(gc);
            for(int a2=0;a2<=1;a2++){
                I m=a2/(2*r);
                I P=U+(1-t)*H+m*(A*U-H)+l*(fmin-I(100001)/100000-I(1)/1000*r);
                if(P.lo()<=0){ok=false;bad=std::max(bad,-P.lo());continue;}
                I Bp=P*W,zr=ipow(1+A*m,2)/Bp,zj=I(J)*J/(Bp*thr);
                if(zr.hi()>=12){ok=false;pos=std::max(pos,zr.hi());}
                if(zj.hi()>=1){ok=false;row=std::max(row,zj.hi());}
            }
        }
    }
    return ok;
}
int rec(int i,int nr,int j,int nt,int k,bool control){
    cnt++;
    if(check(i,nr,j,nt,40,control))return 0;
    if(k>=8||control){
        static bool show=true;
        if(show)printf("refused at r index %d/%d t %d/%d\n",i,nr,j,nt);
        show=false;return 1;
    }
    int s=0;
    for(int z=0;z<2;z++)
        s+=(k%2==0)?rec(2*i+z,2*nr,j,nt,k+1,control):rec(i,nr,2*j+z,2*nt,k+1,control);
    return s;
}
int main(int argc,char**argv){
    int nr=argc>1?atoi(argv[1]):160,nt=argc>2?atoi(argv[2]):12;
    int fail=0;
    for(int i=0;i<nr;i++)for(int j=0;j<nt;j++)fail+=rec(i,nr,j,nt,0,argc>3);
    printf("trial refusals (includes parents) tangent %.6g coef %.0f bad %.5g pos %.5g row %.5g\n",tang,coef,bad,pos,row);
    printf("tests %d final refusals %d\n",cnt,fail);
    puts(fail?"REFUSED":"PASS");return fail>0;
}
