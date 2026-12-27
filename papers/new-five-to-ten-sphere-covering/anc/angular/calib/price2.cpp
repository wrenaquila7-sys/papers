#include "aff.h"
#include <climits>
constexpr int L=68;
using Series=std::array<Aff,L+1>;
void divdiff(Series& a,Aff x){ // synthetic divided difference at x
    for(int j=L-1;j>=1;j--)a[j]+=x*a[j+1];
    for(int j=0;j<L;j++)a[j]=a[j+1];
    a[L]=0;
}
bool control=false;
int nx=0,probes=0,trials=0,shown=0,badP=0,badq=0,badj=0,maxrec=0,maxlevel=0;
double fmaxx=-1e6,fminx=1e6;
struct Range{
    Aff t,r,A,K;
    Param h;
    Series m,z,G;
    // D=E (S-Y)H, V=E Z C, J=E(Y C-B), all multiplied by M, expanded in x and T
    Series d[D+2],v[D+2],e[D+2];
    Range(Aff t,Aff r):t(t),r(r),A((r*r-1)/r/(1-t)),K(r*r),h(t,r){
        if(control)h.C[0]-=I(2);
        AInt p(t);
        p.coeff(0,0,m.data(),L);p.coeff(1,0,z.data(),L);
        G[0]=h.L;G[1]=0;
        for(int j=0;j+2<=L;j++)G[j+2]=G[j]*(1+(j-1)*t)/(j+2);
        Series w;
        for(int k=0;k<=D+1;k++)for(int j=0;j<=k;j++){
            int l=k-j;
            Aff s=comb(k,j)*power(t*r,j),y=j?comb(k-1,j-1)*power(t*r,j-1)*r:0;
            Aff a,b,c;
            if(k){a=(s-y)*h.H[k-1];b=comb(k-1,j)*power(t*r,j)*h.C[k-1];c=y*h.C[k-1];}
            if(k<=D)c-=s*h.B[k];
            p.coeff(k,j,w.data(),L);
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
    Series AA,BB;
    Exit(const Range&p,Aff T):p(p),T(T),x0(T*p.A){
        Series Z,V;
        for(int i=0;i<=L;i++){
            Aff d=p.d[D+1][i],e,v;
            for(int k=D;k>=0;k--){
                d=d*T+p.d[k][i];e=e*T+p.e[k][i];v=v*T+p.v[k][i];
            }
            AA[i]=p.G[i]-d-I(1,1.1e-5)*p.m[i];
            BB[i]=e-I(0,4e-6)*p.m[i];
            Z[i]=p.r*(v+I(0,gc)*p.z[i]);
            V[i]=I(33)/100*p.r*v;
        }
        divdiff(AA,x0);divdiff(AA,x0);divdiff(Z,x0);divdiff(BB,x0);
        for(int i=0;i<=L;i++){AA[i]-=Z[i];BB[i]+=V[i];}
    }
    bool cell(double a,double b,int lev,int lim,bool log=false)const{
        ++nx;maxlevel=std::max(maxlevel,lev);
        I x=box(a,b);
        I M=evaluate(p.m.data(),L,x).widen(1.e-6),Z=evaluate(p.z.data(),L,x).widen(1.e-6);
        I A=evaluate(AA.data(),L,x).widen(1.e-6),B=evaluate(BB.data(),L,x).widen(1.e-6);
        I W(M.lo());
        if(b<=0){
            I c=evaluate(p.G.data(),L,x).widen(1.e-6)-I(101)/100*M
                + I(65)/100*p.r.range()*((p.K.range()-1)/(1-p.t.range())-p.K.range()*x*Z);
            if(c.lo()>0)W+=8*c;
        }
        I h=A*W;
        bool pos=A.lo()>0&&W.lo()>0;
        bool qok=(h*12).lo()>ipow(p.r.range()*Z,2).hi(); 
        bool jok=(h*14/100).lo()>ipow(B,2).hi();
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
        return cell(0,2,0,lim,log)&&cell(-2,0,0,lim,log);
    }
};
int depth=0;
int verify(int i,int nr,int j,int nt,int k,int ns,int level){
    maxrec=std::max(maxrec,level);
    Range p(ay(part(j,nt)/30),ax(1+part(i,nr)*83/200));trials++;
    int s=0;
    for(int l=(k<0?0:k);l<(k<0?ns:k+1);l++){
        Exit z(p,az(part(l,ns)));
        if(z.run(7,level==depth))continue;
        if(level==depth){s++;continue;}
        int rr=level%5;
        for(int o=0;o<2;o++)
            if(rr==0||rr==3)s+=verify(i,nr,j,nt,2*l+o,2*ns,level+1);
            else if(rr==1||rr==4)s+=verify(2*i+o,2*nr,j,nt,l,ns,level+1);
            else s+=verify(i,nr,2*j+o,2*nt,l,ns,level+1);
    }
    return s;
}
int main(int argc,char**argv){
    int nr=argc>1?atoi(argv[1]):160,nt=argc>2?atoi(argv[2]):16,ns=argc>3?atoi(argv[3]):32;
    int stride=argc>4?atoi(argv[4]):1;
    depth=argc>5?atoi(argv[5]):0;control=argc>6;
    int fail=0;
    for(int i=nr-1;i>=0;i-=stride)for(int j=nt-1;j>=0;j-=stride){
        fail+=verify(i,nr,j,nt,-1,ns,0);
        if(stride==1&&j==0&&i%20==0){printf("reached r-index %d, trials %d final refusals %d\n",i,trials,fail);fflush(stdout);}
    }
    printf("grid %d %d %d stride %d depth %d control %d\n",nr,nt,ns,stride,depth,control);
    printf("trial boxes %d probes %d x cells %d depth %d/%d fails %d (pos %d q %d j %d x %.6g..%.6g)\n",trials,probes,nx,maxrec,maxlevel,fail,badP,badq,badj,fminx,fmaxx);
    puts(fail?"REFUSED":stride>1?"SAMPLE PASS":"PASS");
    return fail>0;
}
