#include "center.h"
static double bad=0.,pos=0.,row=0.,tang=0.,coef=0.,maxloss=0;
int cnt=0;
I val(Aff *a,Aff s,int j=0){
    Aff v=a[D]*(j?D:1);
    for(int k=D-1;k>=j;k--)v=v*s+(j?k:1)*a[k];
    return v.range();
}
bool check(int i,int nr,int j,int nt,int ns,bool control){
    Root p(part(j,nt)/35,(200+part(i,nr)*45)/100);
    auto &h=p.q; I t=p.t.range(),r=p.r.range(),K=p.K.range(),A=(K-1)/(1-t);
    I thr=I(13)/100;
    if(control)thr=I(13)/1000;
    I fmin=(h.L/(2*p.p.q[0][0])).range(),cl=p.l.range(),CT=p.T.range();
    if(CT.lo()<=.87||CT.hi()>=.96)return false;
    double b1=std::min(4.,std::max(0.,val(h.B,az(cl),1).m));
    double maxB=0,minB=1.,maxC=0,minC=0,maxCp=0,loss=0;
    bool ok=h.L.range().lo()>.055;
    I HV[128],CV[128],NV[128];assert(ns<=128);
    for(int k=0;k<ns;k++){
        Aff s=az(part(k,ns));I H=val(h.H,s),C=val(h.C,s),B=val(h.B,s);
        I Hd=val(h.H,s,1),Cd=val(h.C,s,1);
        maxB=std::max(maxB,B.hi());minB=std::min(minB,B.lo());
        maxC=std::max(maxC,C.hi());minC=std::min(minC,C.lo());maxCp=std::max(maxCp,Cd.hi());
        double g=(B-b1*(s.range()-cl)).lo();
        if(g<=.50){ok=false;tang=std::max(tang,.50-g);}
        if(H.lo()<=.3||C.lo()<=-.24||H.hi()>=4.5||C.hi()>=1.4||B.lo()<=-.40||B.hi()>=1.4||Hd.lo()<=0||Cd.lo()<=0||Cd.hi()>12.5){ok=false;coef++;}
        HV[k]=H;CV[k]=C;
        NV[k]=s.range()*I(std::min(0.,(A*C.widen(gc)-H).lo()));
        loss=std::max(loss,-NV[k].lo());
    }
    maxloss=std::max(maxloss,loss);
    for(int a1=0;a1<=1;a1++){
        I l=a1/(I(9)/4*r);
        I W=6*(I(55)/100)*K+l*(1+6*(fmin-I(101)/100));
        if(W.lo()<=0)return false;
        for(int k=0;k<ns;k++){
            I H=HV[k],C=CV[k],U=C.widen(gc);
            I P=U+(1-t)*H+l*(NV[k]-t*loss+fmin-I(100001)/100000);
            if(P.lo()<=0){ok=false;bad=std::max(bad,-P.lo());continue;}
            I Bp=P*W;
            for(int a2=0;a2<=1;a2++){
                I m=a2/(I(9)/4*r);
                I J=(I(78)/100-I(22)/100*A*m)*C;
                I jplus=J+l*((I(9)/100)*r*maxC+t*K*maxCp-minB+I(5)/1000);
                I jneg=-J+l*(maxB-I(9)/100*r*minC+I(5)/1000);
                double b=std::max({0.,jplus.hi(),jneg.hi()});
                I zr=ipow(1+A*m,2)/Bp,zj=I(b)*b/(Bp*thr);
                if(zr.hi()>=50){ok=false;pos=std::max(pos,zr.hi());}
                if(zj.hi()>=1){ok=false;row=std::max(row,zj.hi());}
            }
        }
    }
    return ok;
}
int limit=6;
int rec(int i,int nr,int j,int nt,int k,bool control){
    cnt++;
    if(check(i,nr,j,nt,96,control))return 0;
    if(k>=limit||control){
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
    int nr=argc>1?atoi(argv[1]):160,nt=argc>2?atoi(argv[2]):24;
    limit=argc>3?atoi(argv[3]):6;
    int fail=0;
    for(int i=nr-1;i>=0;i--)for(int j=nt-1;j>=0;j--)fail+=rec(i,nr,j,nt,0,argc>4);
    printf("trial refusals (includes parents) tangent %.6g coef %.0f bad %.5g pos %.5g row %.5g maxloss %.5g\n",tang,coef,bad,pos,row,maxloss);
    printf("tests %d final refusals %d\n",cnt,fail);
    puts(fail?"REFUSED":"PASS");return fail>0;
}
