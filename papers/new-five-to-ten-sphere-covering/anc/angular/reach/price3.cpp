#include "aff.h"
#include <climits>
#include "translate.h"
constexpr int L=214;
using Series=std::array<Aff,L+1>;
void divdiff(Series& a,Aff x){ // synthetic divided difference at x
    for(int j=L-1;j>=1;j--)a[j]+=x*a[j+1];
    for(int j=0;j<L;j++)a[j]=a[j+1];
    a[L]=0;
}
bool control=false;
int nx=0,probes=0,trials=0,shown=0,badP=0,badq=0,badj=0,maxrec=0,maxlevel=0;
double fmaxx=-1e6,fminx=1e6;
bool positive;
Series cf[D+2][D+2], gg;
void convert(Series& tgt,Jet *w){
    if(positive)for(int i=L;i>0;i--)for(int k=i-1;k<L;k++)w[k]=w[k]+w[k+1];
    for(int k=0;k<=L;k++)tgt[k]=w[k].limit();
}
void preload(I t){
    Taylor p(t);
    Jet w[L+1];
    w[0]=1;w[1]=0;
    for(int j=0;j+2<=L;j++)w[j+2]=w[j]*(1+(j-1)*p.t)/(j+2);
    convert(gg,w);
    for(int k=0;k<=D+1;k++)for(int j=0;j<=k;j++){
        p.coeff(k,j,w,L);
        convert(cf[k][j],w);
    }
}
struct Range{
    Aff t,r,A,K;
    Param h;
    Series m,z,G;
    // D=E (S-Y)H, V=E Z C, J=E(Y C-B), all multiplied by M, expanded in x and T
    Series d[D+2],v[D+2],e[D+2];
    Range(Aff t,Aff r):t(t),r(r),A((r*r-1)/r/(1-t)),K(r*r),h(t,r){
        if(control)h.C[0]-=I(2);
        m=cf[0][0];z=cf[1][0];
        for(int i=0;i<=L;i++)G[i]=h.L*gg[i];
        for(int k=0;k<=D+1;k++)for(int j=0;j<=k;j++){
            int l=k-j;
            Aff s=comb(k,j)*power(t*r,j),y=j?comb(k-1,j-1)*power(t*r,j-1)*r:0;
            Aff a,b,c;
            if(k){a=(s-y)*h.H[k-1];b=comb(k-1,j)*power(t*r,j)*h.C[k-1];c=y*h.C[k-1];}
            if(k<=D)c-=s*h.B[k];
            const auto&w=cf[k][j];
            for(int i=0;i<=L;i++){
                if(k)d[l][i]+=a*w[i];
                if(l)v[l-1][i]+=b*w[i];
                e[l][i]+=c*w[i];
            }
        }
    }
};
struct Exit {
    const Range &p;
    Aff T,x0;
    Series AA,BB;Aff topA,topB;bool direct;
    Exit(const Range&p,Aff T):p(p),T(T),x0(T*p.A-(positive?1:0)){
        Series Z,V;
        for(int i=0;i<=L;i++){
            Aff d=p.d[D+1][i],e,v;
            for(int k=D;k>=0;k--){
                d=d*T+p.d[k][i];e=e*T+p.e[k][i];v=v*T+p.v[k][i];
            }
            AA[i]=p.G[i]-d-I(1,1.1e-5)*p.m[i];
            BB[i]=e-I(0,5e-6)*p.m[i];
            Z[i]=p.r*(v+I(0,gc)*p.z[i]);
            V[i]=I(22)/100*p.r*v;
        }
        direct=!positive&&x0.range().lo()>.625;
        if(direct){
            topA=-Z[L];topB=V[L];
            for(int k=0;k<=L;k++){
                AA[k]+=x0*Z[k];BB[k]-=x0*V[k];
                if(k){ AA[k]-=Z[k-1];BB[k]+=V[k-1]; }
            }
            return;
        }
        divdiff(AA,x0);divdiff(AA,x0);divdiff(Z,x0);divdiff(BB,x0);
        for(int i=0;i<=L;i++){AA[i]-=Z[i];BB[i]+=V[i];}
    }
    bool cell(double a,double b,int lev,int lim,bool log=false)const{
        ++nx;maxlevel=std::max(maxlevel,lev);
        I x=box(a,b);
        I rt=(p.r*T).range()-x;
        if(rt.lo()>0&&(p.t.range()*rt*rt-(1-p.K.range()*p.t.range())*(1-T.range()*T.range())).lo()>0)return true;
        if(positive)x-=1;
        I M=evaluate(p.m.data(),L,x).widen(1.e-6),Z=evaluate(p.z.data(),L,x).widen(1.e-6);
        I A=evaluate(AA.data(),L,x).widen(1.e-6),B=evaluate(BB.data(),L,x).widen(1.e-6);
        if(direct){
            I den=x-x0.range();assert(den.hi()<-.60);
            I pow=ipow(x,L+1);
            A=(A+topA.range()*pow)/den/den;
            B=(B+topB.range()*pow)/den;
        }
        I W(M.lo());
        if(true){
            I c=evaluate(p.G.data(),L,x).widen(1.e-6)-I(101)/100*M
                + I(66.5,11.5)/100*p.r.range()*((p.K.range()-1)/(1-p.t.range())-p.K.range()*box(a,b)*Z);
            if(c.lo()>0)W+=6*c;
        }
        I h=A*W;
        bool pos=A.lo()>0&&W.lo()>0;
        bool qok=(h*50).lo()>ipow(p.r.range()*Z,2).hi(); 
        bool jok=(h*13/100).lo()>ipow(B,2).hi();
        if(pos&&qok&&jok)return true;
        if(lev<lim){
            double mid=(a+b)*.5;
            return cell(a,mid,lev+1,lim,log)&&cell(mid,b,lev+1,lim,log);
        }
        if(log){
            fmaxx=std::max(b,fmaxx);fminx=std::min(a,fminx);
            if(!pos)badP++;
            if(!qok)badq++;
            if(!jok)badj++;
            if(shown<5){
                printf("FAIL t %.7g +/- %.4g r %.7g +/- %.4g T %.6g +/- %.4g x %.6g +/- %.4g A %.5g +/- %.5g B %.5g +/- %.5g W %.5g M %.5g Z %.5g\n",p.t.c.m,p.t.range().r,p.r.c.m,p.r.range().r,T.c.m,T.range().r,x.m,x.r,A.m,A.r,B.m,B.r,W.lo(),M.lo(),Z.hi());shown++;
            }
        }
        return false;
    }
    bool run(int lim,bool log=false)const{
        ++probes;
        return positive?cell(0,3.25,0,lim,log):cell(-2.25,0,0,lim,log);
    }
};
int depth=0;
int verify(int i,int nr,int j,int nt,int k,int ns,int level,const Range &p){
    maxrec=std::max(maxrec,level);
    int s=0;
    for(int l=(k<0?0:k);l<(k<0?ns:k+1);l++){
        Exit z(p,az(part(l,ns)));
        if(z.run(8,level==depth))continue;
        if(level==depth){s++;continue;}
        int rr=level%3;
        for(int o=0;o<2;o++){
            if(rr!=1)s+=verify(i,nr,j,nt,2*l+o,2*ns,level+1,p);
            else {
                Range v(ay(part(j,nt)/35),ax((200+part(2*i+o,2*nr)*45)/100));trials++;
                s+=verify(2*i+o,2*nr,j,nt,l,ns,level+1,v);
            }
        }
    }
    return s;
}
int main(int argc,char**argv){
    int nr=argc>1?atoi(argv[1]):160,nt=argc>2?atoi(argv[2]):16,ns=argc>3?atoi(argv[3]):32;
    int stride=argc>4?atoi(argv[4]):1;
    depth=argc>5?atoi(argv[5]):0;control=argc>6;
    int fail=0;
    for(int mode=0;mode<2;mode++){
      positive=!mode;
      for(int j=nt-1;j>=0;j-=stride){
        preload(part(j,nt)/35);
        for(int i=nr-1;i>=0;i-=stride){
            Range p(ay(part(j,nt)/35),ax((200+part(i,nr)*45)/100));trials++;
            fail+=verify(i,nr,j,nt,-1,ns,0,p);
        }
        if(stride==1&&j%4==0){printf("side %d reached t-index %d, trials %d final refusals %d\n",mode,j,trials,fail);fflush(stdout);}
      }
    }
    printf("grid %d %d %d stride %d depth %d control %d\n",nr,nt,ns,stride,depth,control);
    printf("trial boxes %d probes %d x cells %d depth %d/%d fails %d (pos %d q %d j %d x %.6g..%.6g)\n",trials,probes,nx,maxrec,maxlevel,fail,badP,badq,badj,fminx,fmaxx);
    puts(fail?"REFUSED":stride>1?"SAMPLE PASS":"PASS");
    return fail>0;
}
