#pragma once
#include "rates.hpp"
namespace Proof37 {
struct Entry{
 V key{};
 I v;
 Vec a;
 Z score=0;
};
constexpr unsigned sizeCache=1<<17;
vector<Entry> cache(sizeCache);
Z hits=0,misses=0,attempts=0;
I radcoef[6];
I arrow(I s){return 2*(2*feeBudget-mu*(1-part(2*root(s),3)-root(part(1-part(2*s,3),3))));}
void initCoef(int kind){
 for(int i=0;i<6;i++){
    int n=kind==0?0:kind==1?int(i==1||i==3||i==4):int(i!=1)+int(i==0);
    radcoef[i]=2+n*budget;
 }
}
const Entry* corner(const V&x,int kind){
 uint64_t h=17;
 for(auto y:x)h=h*1000003u+uint64_t(y);
 h^=h>>31;h*=0x9e3779b97f4a7c15ULL;h^=h>>29;
 auto&r=cache[(h>>35)&(sizeCache-1)];
 if(r.key==x){++hits;return &r;}
 ++misses; Vec s;
 for(int i=0;i<6;i++)s[i]=one(x[i]);
 I v=root(volume2(s));
 I value=-(4+(kind==0?0:kind==1?1:2)*budget)*PI;
 for(int i=0;i<6;i++){
    auto u=adj[i];
    I n=part(s[i]*(s[u[0]]+s[u[1]]+s[u[2]]+s[u[3]]-s[i]-2*s[i^1])-(s[u[0]]-s[u[1]])*(s[u[2]]-s[u[3]]),2);
    I a=at2(2*root(s[i])*v,n);r.a[i]=deg(a);
    value=value+a*radcoef[i];
    if(kind==3&&i==0)value=value-a*one(max(Z(0),arrow(s[0]).r));
 }
 r.v=v;r.key=x;r.score=value.l;
 return &r;
}
struct Deriv{
 Vec s,rs,N,psi,z;
 I D,v,H[4],flux[4][6],df[6][6];
 I sec[6][6],own[6],paid[6],cap[6];
 bool init(const Box&b,const Cost&c,int kind,I target){
   D=sq(c.V);v=c.V;N=c.N;
   for(int i=0;i<6;i++){
      s[i]=I(b.l[i],b.r[i]);rs[i]=root(s[i]);z[i]=inv(2*s[i]);
   }
   for(int t=0;t<4;t++){
      auto h=inc[t];int k[3]={h[0]^1,h[1]^1,h[2]^1};
      I m=s[k[0]],n=s[k[1]],p=s[k[2]];
      H[t]=4*m*n-sq(m+n-p);
      if(H[t].l<Q/32)return false;
      for(int j=0;j<3;j++)flux[t][k[j]]=2*(s[k[(j+1)%3]]+s[k[(j+2)%3]]-s[k[j]])/H[t];
   }
   Vec E;
   for(int i=0;i<6;i++){
      auto h=adj[i];
      E[i]=in(part(H[fidx[i][0]]*H[fidx[i][1]],4),sq(N[i])+4*D*s[i]);
      if(E[i].l<Q/256)return false;
      psi[i]=2*v*rs[i]/E[i];
      df[i][i]=part(s[h[0]]+s[h[1]]+s[h[2]]+s[h[3]],2)-s[i]-s[i^1];
      df[i][i^1]=-s[i];
      for(int j=0;j<4;j++)df[i][h[j]]=part(s[i]-s[h[j^2]]+s[h[j^3]],2);
      paid[i]=radcoef[i]-2*rs[i];
   }
   if(kind==3){
      if(s[0].l<Q/16)return false;
      I cost=arrow(s[0]);
      if(cost.l<0)return false;
      paid[0]=paid[0]-cost;
   }
   for(int j=0;j<6;j++){
      I w=one(b.r[j]-b.l[j]),u=w/(4*D);
      I l=N[j^1]*u,l2=in(-s[j^1]*w*u-sq(l),-E[j^1]*sq(u));
      cap[j]=-target*v*l2;
      for(int i=0;i<6;i++){
         I li=l,li2=l2;
         if(i==j){
            li=l+w*z[i];li2=l2+2*w*z[i]*l-sq(w*z[i]);
         }
         I first=psi[i]*(N[i]*li-df[i][j]*w);
         if(i==j)own[i]=w*first;
         sec[i][j]=psi[i]*(N[i]*li2+(i==j?sq(w):I(0)))
                    -first*w*(flux[fidx[i][0]][j]+flux[fidx[i][1]][j]);
      }
   }
   if(kind==3){
      I t=rs[0],y=root(part(1-part(2*s[0],3),3));
      I l=2*mu*(inv(3*t)-inv(9*y));
      I l2=-2*mu*(inv(6*t*t*t)+inv(81*y*y*y));
      I a=at2(2*t*v,N[0]);I w=one(b.r[0]-b.l[0]);
      cap[0]=cap[0]-2*l*own[0]-l2*a*sq(w);
   }
   return true;
 }
 Z loss(int i,I lambda=0,I mixed=0)const{
   I m=paid[i]-lambda;
   Z r=0;
   for(int j=0;j<6;j++){
      I v=m*sec[i][j];
      if(i==j)v=v-(2*mixed+inv(rs[i]))*own[i];
      r+=max(Z(0),v.r);
   }
   return (r+7)/8;
 }
 Z fixed(int kind)const{
    Z v=0;for(auto &c:cap)v+=max(Z(0),c.r);
    v=(v+7)/8;
    for(int i=0;i<6;i++)if((kind==1&&(i==1||i==3||i==4))||(kind>=2&&i!=1))v+=loss(i);
    return v;
 }
};
struct Lift{
 Z n=0,m=1,u=0,v=0;
 bool add(Z a,Z p){
   if(p>0&&W(a)*m+W(n)*p<=0)n=-a,m=p;
   if(p<0&&(!v||W(a)*v<W(u)*(-p)))u=a,v=-p;
   if(!p&&a<=0)return false;
   return !v||W(n)*v<W(u)*m;
 }
};
#include "support38.hpp"
#include "cap38.hpp"
#if P03_FAST
struct TariffMemo{
  Z angle=-1,frac=-1;
  int base=-1;
  unsigned valid=0;
  Z value[18]{};
  static TariffMemo& lookup(int j,Z u,Z a){
    static TariffMemo data[32768];
    uint64_t key=uint64_t(a)*1000003u+uint64_t(u)+uint64_t(j);
    auto& row=data[(key*UINT64_C(11400714819323198485))>>49];
    if(row.angle!=a||row.frac!=u||row.base!=j){
       row.angle=a;row.frac=u;row.base=j;row.valid=0;
    }
    return row;
  }
  Z get(int t,int k,Z w){
    if(!(valid>>t&1u)){
      auto v=[&](int i){return interpolate(f[i][t][k],f[i][t][k+1],w);};
      value[t]=interpolate(v(base),v(base+1),frac);
      valid|=1u<<t;
    }
    return value[t];
  }
};
#endif
// Extra strong-face flags. Input subject to the independent cycle check.
// f will be the upper envelope, replacing only K=5 strong-face rows.
namespace Project {
int th[37];
Z menu[37][15][6][60];
constexpr int choice[3][3]={{0,1,2},{-1,3,4},{-1,-1,5}};
bool eligible(int t){return t<15 && t%3==1;}
void load(const char* file){
   assert(tab.na==60);
   string w(file);assert(w.ends_with(".tab"));w.resize(w.size()-4);
   ifstream labels(w+".threshold"),data(w+".extra");
   for(int &x:th){assert(labels>>x);assert(0<=x&&x<=66);}
   for(int j=0;j<37;j++){
      Z extra[8][60];
      for(auto &r:extra)for(Z &v:r){
         assert(data>>v);
         assert(-Table37::S/2<=v&&v<=Table37::S/2);
         assert(th[j]||v==0);
         v*=4096;
      }
      for(int t=1;t<15;t+=3){
         int n=t<9?2:1;
         int idx=t<9?2*(t/3):3+t/3;
         for(int k=0;k<60;k++){
            Z raw=f[j][t][k];
            for(int l=0;l<=n;l++)for(int u=l;u<=n;u++){
               Z best=-2*Q;
               for(int m=l;m<=u;m++)best=max(best,raw+(m?extra[idx+m-1][k]:0));
               assert(-Q/2<=best&&best<=Q/2);
               menu[j][t][choice[l][u]][k]=best;
            }
            f[j][t][k]=menu[j][t][choice[0][n]][k];
         }
      }
   }
   string s;assert(labels&&!(labels>>s)&&labels.eof());
   assert(data&&!(data>>s)&&data.eof());
}
const Z *curve(const Box&b,int i,int j,int t,int d){
    if(!eligible(t)||!th[j])return f[j][t];
    assert(d==3||d==1||d==0);
    int l=0,u=0;
    for(int z=0;z<2;z++)if(z!=d){
        int r=adj[i][2*z],s=adj[i][2*z+1];
        I phi=phase(I(b.l[r],b.r[r]),I(b.l[s],b.r[s]),I(b.l[i],b.r[i]));
        l+=phi.r<=Q*th[j];
        u+=phi.l<=Q*th[j];
    }
    assert(l<=u&&u<=(d==3?2:1));
    return menu[j][t][choice[l][u]];
}
}

namespace Project {
// Constant lower bound on surplus in a knotwise envelope, across all touched angle cells.
// The active thresholds are identical at the two length nodes when both are present.
static Z surplus(int t,int j,I x,I y,const Z*L,const Z*R){
    const int n=t<9?2:1;
    assert(eligible(t)&&(th[j]==0||th[j+1]==0||th[j]==th[j+1]));
    // It suffices to range over *all* common counts, even if some are
    // absent from this particular envelope. Use singleton comparisons to
    // exclude any outside the selected envelope at either end.
    Z use=0;
    for(int u=0;u<=n;u++){
        bool applies=true;
        for(int h:{j,j+1})if(th[h]){
           const Z *p=(h==j?L:R);
           bool ok=false;
           for(int l=0;l<=u;l++)for(int r=u;r<=n;r++)ok|=p==menu[h][t][choice[l][r]];
           if(!ok)applies=false;
        }
        if(applies)use|=1<<u;
    }
    assert(use);
    Z out=4*Q;
    for(int u=0;u<=n;u++)if(use>>u&1){
        auto excess=[&](int h,Z z){
            int a=cell[z>>prec];
            if(!th[h])return Z(0);
            auto p=h==j?L:R;
            auto q=menu[h][t][choice[u][u]];
            Z d=p[a]-q[a],e=p[a+1]-q[a+1];
            assert(d>=0&&e>=0&&theta[a]<=z&&z<=theta[a+1]);
            return d+floorq(W(e-d)*(z-theta[a]),theta[a+1]-theta[a]);
        };
        auto add=[&](Z z){
           Z d=excess(j,z),e=excess(j+1,z);
           Z w=64*((e>=d?x.l:x.r)-low-step*j);
           assert(0<=w&&w<=Q);
           out=min(out,d+fm(e-d,w));
        };
        add(y.l);add(y.r);
        for(int i=cell[y.l>>prec]+1;theta[i]<y.r;i++)add(theta[i]);
    }
    return out;
}
}
struct Tariff{
 const Z *L=nullptr,*R=nullptr;bool custom=false;
 static constexpr int MJ=15;
 struct Jump{Z a,cL,cR;};
 Jump jump[MJ];int nj=0;
 Z loss=0;
 bool init(const Deriv&d,int i,int t,int j,I x,I y,const Box&box,int dir){
   L=Project::curve(box,i,j,t,dir);R=Project::curve(box,i,j+1,t,dir);
   custom=(L!=f[j][t]||R!=f[j+1][t]);
   int l=cell[y.l>>prec],r=cell[y.r>>prec];
   if(r-l>MJ)return false;
   I lam{},mix{},prev{};
   Z plus=0,minus=0;
   for(int k=l;k<=r;k++){
      int w=tab.a[k+1]-tab.a[k];
      I a=part(one(L[k+1]-L[k]),w);
      I b=part(one(R[k+1]-R[k]),w);
      I h=64*(b-a);
      I z=in(a+(x-one(low+step*j))*h,unite(a,b));
      if(k>l){
        I u=prev-z;
        if(u.r>0&&theta[k]<y.r){
           Z q=floorq(W(y.r-theta[k])*Q,y.r-y.l);
           jump[nj++]={theta[k],cm(q,u.r),cm(Q-q,u.r)};minus+=cm(q,u.r);plus+=cm(Q-q,u.r);
        }
      }
      if(x.l<x.r)mix=(k==l?h:unite(mix,h));
      lam=(k==l?z:unite(lam,z));
      prev=z;
   }
   lam=lam+I(-minus,plus);
   loss=d.loss(i,180*lam/PI,180*mix/PI);
   if(custom) loss-=Project::surplus(t,j,x,y,L,R);
   return true;
 }
#if P03_FAST
 Z at(TariffMemo& row,int t,I a,int k,Z w,Z addition)const{
   Z base=custom?interpolate(interpolate(L[k],L[k+1],w),interpolate(R[k],R[k+1],w),row.frac)
                 :row.get(t,k,w);
   Z v=base+addition+loss+(a.r-a.l)+1;
#else
 Z at(int t,int j,Z u,I a,int k,Z w,Z addition)const{
   auto val=[&](int v){
      const Z *p=v==j?L:R; return interpolate(p[k],p[k+1],w);
   };
   Z v=interpolate(val(j),val(j+1),u)+addition+loss+(a.r-a.l)+1;
#endif
   for(int i=0;i<nj;i++){
      auto q=jump[i];
      v+=max(cm(q.cL,q.a-a.l),cm(q.cR,a.r-q.a));
   }
   return v;
 }
};
// Affine bounds on AI phase charges. See the phase estimates in the paper.
// All discounts below are from the box upper bound in a fixed (station,grade) pair.
struct AIPhase {
   Z discount[3][8]{};
   bool used=false;
   int tag[64];
   Z get(int corner,int grade)const{return used?discount[grade][tag[corner]]:0;}
   void prepare(const Box&b,const Side&edge,int i,int end,int s0,Z lo,Z hi){
      if(end>=2||!edge.profile.active||lo>hi)return;
      I all=edge.profile.ph[end];
      if(all.l<0||all.r>=70*Q||all.r-all.l>12*Q)return;
      int l=adj[i][2*end],r=adj[i][2*end+1];
      int axis[3]={i,l,r};
      I s=edge.s,x(b.l[l],b.r[l]),y(b.l[r],b.r[r]);
      I point[8];
      for(int h=0;h<tab.nf;h++){
         const Z R=tab.r[h]*Q,H=tab.h[h]*Q;
         const Z base=min({H,all.l-R,70*Q-all.r});
         if(base<=0||base==H)continue;
         for(int k=0;k<3;k++){
           // The true coefficient is at least this throughout the interval.
           Z L=bp[s0][k][h],D=bp[s0+1][k][h]-L;
           Z coeff=L+fm(D,D>=0?lo:hi);
           assert(coeff>=0);
           if(!coeff)continue;
           if(!used){
              I n=x+y-s,t=root(s),w=t*n,z=(6-4*s)*x*y-part(3*sq(n),2);
              if(z.l<Q/512||n.l<=0)return;
              I q=90/(PI*root(z)*(z+sq(w)));
              I der[]={q*(w*(3*n-4*x*y)+z*(2*t-n/t)),
                       q*(w*((6-4*s)*y-3*n)-2*t*z),
                       q*(w*((6-4*s)*x-3*n)-2*t*z)};
              I center=phase(one(b.x[l]),one(b.x[r]),one(b.x[i]));
              for(int k=0;k<8;k++){
                 I v=center;
                 for(int d=0;d<3;d++){
                    int a=axis[d];Z delta=((k>>d&1)?b.r[a]:b.l[a])-b.x[a];
                    v=v+der[d]*one(delta);
                 }
                 point[k]=v;
              }
              for(int m=0;m<64;m++)tag[m]=(m>>i&1)+2*(m>>l&1)+4*(m>>r&1);
              used=true;
           }
           for(int m=0;m<8;m++){
              Z v=min({H,point[m].l-R,70*Q-point[m].r})-base;
              discount[k][m]+=floorq(W(coeff)*v,2*H);
           }
         }
      }
   }
};
#ifdef II_CORRECTION
struct IIPhase {
   Z discount[3][8]{};
   bool used=false;
   int tag[64];
   Z get(int corner,int grade)const{return used?discount[grade][tag[corner]]:0;}
   void prepare(const Box&b,const Side&edge,int i,int end,int s0,Z lo,Z hi){
      if(end>=2||!edge.profile.active||lo>hi)return;
      I all=edge.profile.ph[end];
      if(all.l<0||all.r>=70*Q||all.r-all.l>12*Q)return;
      int l=adj[i][2*end],r=adj[i][2*end+1];
      int axis[3]={i,l,r};
      I s=edge.s,x(b.l[l],b.r[l]),y(b.l[r],b.r[r]);
      I point[8];
      for(int h=0;h<tab.nf;h++){
         const Z R=tab.r[h]*Q,H=tab.h[h]*Q;
         const Z base=all.r-R;
         if(edge.profile.mmax[h]>min(edge.ang.r,180*Q-edge.ang.l))continue;
         if(base<=0||base>H||base>70*Q-all.l)continue;
         for(int k=0;k<3;k++){
           // The true coefficient is at least this throughout the interval.
           Z L=bp[s0][k][h],D=bp[s0+1][k][h]-L;
           Z coeff=L+fm(D,D>=0?lo:hi);
           assert(coeff>=0);
           if(!coeff)continue;
           if(!used){
              I n=x+y-s,t=root(s),w=t*n,z=(6-4*s)*x*y-part(3*sq(n),2);
              if(z.l<Q/512||n.l<=0)return;
              I q=90/(PI*root(z)*(z+sq(w)));
              I der[]={q*(w*(3*n-4*x*y)+z*(2*t-n/t)),
                       q*(w*((6-4*s)*y-3*n)-2*t*z),
                       q*(w*((6-4*s)*x-3*n)-2*t*z)};
              I center=phase(one(b.x[l]),one(b.x[r]),one(b.x[i]));
              for(int k=0;k<8;k++){
                 I v=center;
                 for(int d=0;d<3;d++){
                    int a=axis[d];Z delta=((k>>d&1)?b.r[a]:b.l[a])-b.x[a];
                    v=v+der[d]*one(delta);
                 }
                 point[k]=v;
              }
              for(int m=0;m<64;m++)tag[m]=(m>>i&1)+2*(m>>l&1)+4*(m>>r&1);
              used=true;
           }
           for(int m=0;m<8;m++){
              Z v=floorq(W(base)*(all.r-point[m].r),max(base,all.r-all.l));
              discount[k][m]+=floorq(W(coeff)*v,2*H);
           }
         }
      }
   }
};
#endif

// Additional corner credits from piecewise-affine BGG face fees.
// Only applied where the transfer has also modified the box target.
struct RampLift {
    struct Piece {
        int i,l,r;
        Z bulk;
        bool fixed;
    } face[3]{};
    int n=0;
    bool receive=false;
    Z hold=0;
    RampLift(const Box&b,const Cost&c,int kind){
#ifdef EXTENDED_RECEIPT
        if(!kind||(kind==3&&(markedMode==1||b.l[0]<3*(Q/8))))return;
        auto positive=[&](int i){ return fm(2*root(one(b.l[i])).l,c.V.l); };
        auto fits=[&](int i){ return 3*c.N[i].l+positive(i)>0; };
        if(kind==3&&c.N[0].r>=positive(0))return;
#else
        if(!kind||(kind==3&&markedMode!=2))return;
#endif
        receive=kind==3;
        auto add=[&](int i,int l,int r){
            Z lo=25*(Q/32),mid=33*(Q/32),hi=40*(Q/32);
            if(receive){
                if(b.l[i]<lo||b.r[i]>mid||b.l[l]<mid||b.l[r]<mid||b.r[l]>hi||b.r[r]>hi)return;
#ifdef EXTENDED_RECEIPT
                if(!fits(l)||!fits(r))return;
#else
                if(c.N[l].l<=0||c.N[r].l<=0)return;
#endif
            }else if(b.r[i]<lo||b.l[i]>mid||b.r[l]<mid||b.r[r]<mid||b.l[l]>hi||b.l[r]>hi)return;
            auto sq=[&](int t){return I(b.l[t],b.r[t]);};
            I raw=rat(3,100)*(sq(l)+sq(r)+part(5*sq(i),8)-rat(177,64));
            I peak=rat(32,10000);
            if(receive){
                if(raw.l<=0||raw.l>=peak.l)return;
                face[n++]={i,l,r,raw.l,false};
            }else{
                Z cap=clamp(raw.r,Z(0),peak.r);
                if(!cap)return;
                face[n++]={i,l,r,cap,raw.r>=peak.r};
                hold=kind==1?max(hold,cap):hold+cap;
            }
        };
        if(kind==1){add(0,3,4);add(2,1,4);add(5,1,3);}
        else{add(1,2,4);add(1,3,5);}
    }
    Z delta(const V&v,int kind)const{
        Z a=0;
        for(int j=0;j<n;j++){
            auto [i,l,r,bulk,fixed]=face[j];
            I raw=rat(3,100)*(one(v[l])+one(v[r])+part(5*one(v[i]),8)-rat(177,64));
            if(receive)a+=min(raw.l,rat(32,10000).l)-bulk;
            else{
                Z p=fixed?bulk:max(Z(0),raw.r);
                a=kind==1?max(a,p):a+p;
            }
        }
        return receive?a:hold-a;
    }
};

struct Multilinear{
 Deriv deriv;
 Entry e[64];
 I angle[6];
 Z planeAt[64];
 bool run(const Box&b,const Plane&p,const Cost&c,const Rates&r,unsigned masks,int kind,I target){
   if(c.V.l<Q/6||b.width>Q/32)return false;
   ++attempts;
   RawCap38 cap38;
   bool yes38=kind==3&&cap38.init(b,c);
   if(yes38)target=gb;
   if(!deriv.init(b,c,kind,target))return false;
   int j[6]{};I work[6];bool hit[6]{};
   for(int i=0;i<6;i++){
     hit[i]=!kind||(kind==1&&(i==0||i==2||i==5))||(kind>=2&&i==1);
     if(!hit[i])continue;
     if((b.l[i]<low&&b.r[i]>low)||(b.l[i]<high&&b.r[i]>high))return false;
     Z l=clamp(b.l[i],low,high),u=clamp(b.r[i],low,high);
     j[i]=seg(l);work[i]=I(l,u);
     if(u>low+(j[i]+1)*step)return false;
   }
   RampLift rl(b,c,kind);
   Z common=deriv.fixed(kind);
   for(int i=0;i<6;i++)if(hit[i]&&!r.side[i].span.valid)common+=deriv.loss(i);
   for(int k=0;k<64;k++){
      V v;Z z=p.d;
      for(int i=0;i<6;i++){
         v[i]=(k>>i&1)?b.r[i]:b.l[i];
         z+=fm(p.w[i],v[i]);
      }
      e[k]=*corner(v,kind);planeAt[k]=z;
      if(yes38)e[k].score-=cap38.charge(v,b.x);
      e[k].score-=cm(target.r,e[k].v.r)+common;
      if(rl.n)e[k].score+=rl.delta(v,kind);
      for(int i=0;i<6;i++)if(hit[i])angle[i]=k?unite(angle[i],e[k].a[i]):e[k].a[i];
   }
   for(int i=0;i<6;i++)if(hit[i]&&r.side[i].span.valid){
      Z v=0;for(auto a:deriv.sec[i])v+=magnitude(a);
      v=(v+7)/8;
      angle[i]=in(angle[i]+180*I(-v,v)/PI,r.side[i].ang);
   }
   for(unsigned u=masks;u;u&=u-1){
      int m=countr_zero(u);
      Tariff a[6][18];int start[6]{},end[6]{};
      Z phase[6][2][3]{},frac[6][2]{};
      for(int i=0;i<6;i++)if(hit[i]&&r.side[i].span.valid){
        auto&t=r.side[i];
        int d=flags(m,i);
        start[i]=d==3?0:d==2?15:9;end[i]=d==3?9:d==2?18:15;
        for(int k=start[i];k<end[i];k++)if(!a[i][k].init(deriv,i,k,j[i],work[i],angle[i],b,d))return false;
        for(int b=0;b<2;b++){
          Z l=64*((b?work[i].r:work[i].l)-low-step*j[i]);
          frac[i][b]=l;
          if(d!=3)for(int k=0;k<3;k++){
             phase[i][b][k]=interpolate(t.profile.charge(j[i],k,d),t.profile.charge(j[i]+1,k,d),l);
          }
        }
      }
      Lift lift;
      static constexpr Z pad=4096*Q;
      using U=uint64_t;
      alignas(64) U data[6][9][64],sum[64]{};
      for(int i=0;i<6;i++){
#if P03_FAST
         if(!end[i]){fill_n(data[i][0],64,U(pad));continue;}
#endif
         int d=flags(m,i),q0=(d==3?0:d==2?15:9);
         AIPhase ai;
#ifdef II_CORRECTION
         IIPhase leg[2];
         if(d==2&&end[i])for(int z=0;z<2;z++)leg[z].prepare(b,r.side[i],i,z,j[i],frac[i][0],frac[i][1]);
#endif
         if(d<2&&end[i])ai.prepare(b,r.side[i],i,d,j[i],frac[i][0],frac[i][1]);
         for(int k=0;k<64;k++){
           Z z[18]{};I b=e[k].a[i];int c=cell[b.l>>prec];
           Z w=(b.l-theta[c])/(tab.a[c+1]-tab.a[c]);
#if P03_FAST
           auto& row=TariffMemo::lookup(j[i],frac[i][k>>i&1],b.l);
           for(int t=start[i];t<end[i];t++)
#ifdef II_CORRECTION
             z[t]=a[i][t].at(row,t,b,c,w,phase[i][k>>i&1][t%3]-ai.get(k,t%3)-leg[0].get(k,t%3)-leg[1].get(k,t%3));
#else
             z[t]=a[i][t].at(row,t,b,c,w,phase[i][k>>i&1][t%3]-ai.get(k,t%3));
#endif
#else
           for(int t=start[i];t<end[i];t++)
#ifdef II_CORRECTION
             z[t]=a[i][t].at(t,j[i],frac[i][k>>i&1],b,c,w,phase[i][k>>i&1][t%3]-ai.get(k,t%3)-leg[0].get(k,t%3)-leg[1].get(k,t%3));
#else
             z[t]=a[i][t].at(t,j[i],frac[i][k>>i&1],b,c,w,phase[i][k>>i&1][t%3]-ai.get(k,t%3));
#endif
#endif
           auto put=[&](int n,Z v){
              assert(-pad<=v&&v<=pad);data[i][n][k]=U(v+pad);
           };
           if(d==2)put(0,max({z[15],z[16],z[17]}));
           else for(int q=0;q<=(d==3?2:1);q++){
              put(6+q,z[q0+3*q+2]);
              for(int a=0;a<=q;a++)put(q*(q+1)/2+a,max(z[q0+3*a],z[q0+3*q+1]));
           }
         }
      }
      int active=0;for(int i=0;i<6;i++)if(flags(m,i)!=2)active|=1<<i;
      for(int b=active;;b=(b-1)&active){
         auto slot=[&](int i){
#if P03_FAST
            if(!end[i])return 0;
#endif
            int d=flags(m,i);if(d==2)return 0;
            int q0=d==3?0:9;auto t=pattern.tags[m][b][i];
            int q=(t[2]-q0)/3,w=(t[0]-q0)/3;
            return (b>>i&1)?6+q:q*(q+1)/2+w;
         };
         const U *a0=data[0][slot(0)],*a1=data[1][slot(1)],*a2=data[2][slot(2)],
                 *a3=data[3][slot(3)],*a4=data[4][slot(4)],*a5=data[5][slot(5)];
         for(int k=0;k<64;k++)
            sum[k]=max(sum[k],a0[k]+a1[k]+a2[k]+a3[k]+a4[k]+a5[k]);
         if(!b)break;
      }
      Z v[64];bool ok=true;
      for(int k=0;k<64;k++){
        v[k]=e[k].score+6*pad-Z(sum[k]);
        if(ok&&!lift.add(v[k],planeAt[k]))ok=false;
      }
      if(!ok){
         Support38 p38;
         p38.setup(b,kind,masks,m);
         if(!p38.certify(v,planeAt))return false;
      }
   }
   if(yes38)++RawCap38::passes;
   return true;
 }
};
}
