#pragma once
// Included in Proof37. The reciprocal volume is the same at every charged edge.
// At the two ends of its interval we use affine upper supports and only then
// take the maximum over compatible gradings of the tetrahedron.
namespace Shared38 {
inline Z visit=0,helped=0;
bool refineV(const Box& b, Cost& c){
  // With the present normalization v=6 Vol, every base a,b,c satisfies
  // Phi^2 <= (6*H(a,b,c)-16abc)*v^2 by the face power identity.
  for(const auto &aux:inc){
    I s[6];Z x[6],r[6];
    for(int i=0;i<3;i++)for(int j=0;j<2;j++){
      int e=aux[i]^(j==0),k=i+3*j;
      x[k]=b.x[e];r[k]=b.r[e]-b.x[e];
      s[k]=I(b.l[e],b.r[e]);
    }
    I phi=-2*one(x[0])*one(x[1])*one(x[2]);
    I rad=6*(4*one(x[0])*one(x[1])-sq(one(x[0]+x[1]-x[2])))+8*phi;
    Z dp=0,dr=0;
    for(int i=0;i<3;i++){
      int j=(i+1)%3,k=(i+2)%3;
      phi=phi+one(x[i])*one(x[j]+x[k]-x[i])*one(x[i+3]);
      I a=(s[j]+s[k]-2*s[i])*s[i+3]+s[j]*s[j+3]+s[k]*s[k+3]-2*s[j]*s[k];
      I h=s[i]*(s[j]+s[k]-s[i]);
      I g=12*(s[j]+s[k]-s[i])-16*s[j]*s[k];
      dp+=cm(magnitude(a),r[i])+cm(magnitude(h),r[i+3]);
      dr+=cm(magnitude(g),r[i]);
    }
    Z top=rad.r+dr;
    if(top<0)return false;
    Z bot=max(phi.l,-phi.r)-dp;
    if(bot<=0)continue;
    Z u=root(one(top)).r;
    if(!u||W(u)*c.V.r<W(bot)*Q)return false;
    c.V.l=max(c.V.l,floorq(W(bot)*Q,u));
  }
  return c.V.l<=c.V.r;
}
struct Bounds{
  Z q[2][6][4][18]{};
  Z vals[2]{};
  Z Jlo=0,Jhi=0;
  int sideSign=0;
  void angle(const Side&s,I n){
    sideSign=0;
    if(n.l>Q/128)sideSign=1;
    else if(n.r<-Q/128)sideSign=-1,n=-n;
    if(!sideSign)return;
    I m=2*root(s.s);
    Jlo=floorq(W(deg(at2(lo(m)*one(vals[1]),hi(n))).l)*Q,vals[1]);
    Jhi=ceilq(W(deg(at2(hi(m)*one(vals[0]),lo(n))).r)*Q,vals[0]);
    assert(0<=Jlo&&Jlo<=Jhi&&Jhi<20000*Q);
  }
  void entry(const Side&s,int i,int d,int t){
    Z raw[2]={dead,dead},aff[2]={dead,dead};
    int g=t%3;
    for(int j=s.span.l;j<=s.span.r+1;j++){
      Z phase=d==3?0:s.profile.charge(j,g,d);
      Z h=above(j,t,s.ang)+phase;
      Z A[2]={ceilq(W(h)*Q,vals[0]),ceilq(W(h)*Q,vals[1])};
      Z B[2]={dead,dead};
      if(sideSign){
        Z u=phase,w=0;
        if(d==2&&phase>0){
          u=0;Z limit=sideSign>0?s.ang.r:180*Q-s.ang.l;
          for(int a=0;a<activeCount[j][g];a++){
            int l=activeTerms[j][g][a];
            if(s.profile.mmax[l]>=limit)w+=ceilq(bp[j][g][l],2*tab.h[l]);
            else u+=cm(s.profile.extra[2][l],bp[j][g][l]);
          }
        }
        Z inc=cm(w,Jhi);
        int begin=cell[s.ang.l>>prec],end=cell[s.ang.r>>prec];
        for(int l=begin;l<=end;l++){
          Z span=theta[l+1]-theta[l];
          Z shift=sideSign>0?theta[l]:180*Q-theta[l];
          Z dy=(f[j][t][l+1]-f[j][t][l])*sideSign;
          Z b=f[j][t][l]-floorq(W(shift)*dy,span)+u;
          Z k=ceilq(W(dy)*(dy>0?Jhi:Jlo),span)+inc;
          for(int r=0;r<2;r++)B[r]=max(B[r],ceilq(W(b)*Q,vals[r])+k);
        }
      }
      // A station-specific convex choice. Same station, same line at both ends.
      if(!sideSign||A[0]+A[1]<B[0]+B[1]){
        B[0]=A[0];B[1]=A[1];
      }
      for(int r=0;r<2;r++){
        if(j==s.span.l){raw[r]=A[r];aff[r]=B[r];}
        else{
          if(j==s.span.l+1){
            raw[r]=interpolate(raw[r],A[r],s.span.wl);
            aff[r]=interpolate(aff[r],B[r],s.span.wl);
          }
          if(j<=s.span.r){
            raw[r]=max(raw[r],A[r]);aff[r]=max(aff[r],B[r]);
          } else {
            // The previous value is the maximum over all left positions, hence
            // also an upper bound for the interpolant at the right cell start.
            Z weight=s.span.wr;
            if(s.span.l==s.span.r){
              // The interpolant at wl, not at 0, is stored so far.
              // Interpolate toward the station with (wr-wl)/(1-wl).
              if(s.span.wl==Q)continue;
              auto right=[&](Z x,Z y){return x+ceilq(W(y-x)*(weight-s.span.wl),Q-s.span.wl);};
              raw[r]=max(raw[r],right(raw[r],A[r]));
              aff[r]=max(aff[r],right(aff[r],B[r]));
            }else{
              raw[r]=max(raw[r],interpolate(raw[r],A[r],weight));
              aff[r]=max(aff[r],interpolate(aff[r],B[r],weight));
            }
          }
        }
      }
    }
    Z old=s.charge[d][t];
    auto score=[](Z x,Z y){return 3*max(x,y)+min(x,y);};
    Z *best=score(raw[0],raw[1])<=score(aff[0],aff[1])?raw:aff;
    for(int r=0;r<2;r++)q[r][i][d][t]=score(best[0],best[1])<score(old,old)?best[r]:old;
  }
  Z upper(const Rates&rates,const Cost&c,int k,unsigned masks,Z vmin){
    assert(k==0||k==1);
    vals[0]=max(c.V.l,vmin);
    vals[1]=c.V.r;
    if(vals[1]<vals[0])return dead;
    ++visit;
    for(int i=0;i<6;i++){
      if(k&&i!=0&&i!=2&&i!=5)continue;
      const Side&s=rates.side[i];if(!s.span.valid)continue;
      unsigned opts=0;
      for(unsigned a=masks&~1u;a;a&=a-1)opts|=1u<<flags(countr_zero(a),i);
      angle(s,c.N[i]);
      for(int d=0;d<4;d++)if(opts>>d&1){
         int l=d==3?0:d==2?15:9,h=d==3?9:d==2?18:15;
         for(int t=l;t<h;t++)entry(s,i,d,t);
      }
    }
    Z best=(masks&1)?rates.upper(0,k):dead;
    for(unsigned a=masks&~1u;a;a&=a-1){
      int m=countr_zero(a);
      for(int u=0;u<(k?8:64);u++){
        int b=k?(u&1)|((u&2)<<1)|((u&4)<<3):u;
        Z val[2]{};
        for(int i=0;i<6;i++){
          if(k&&i!=0&&i!=2&&i!=5)continue;
          const auto*t=pattern.tags[m][b][i];
          for(int r=0;r<2;r++){
             const auto*p=q[r][i][pattern.modes[m][i]];
             val[r]+=(b>>i&1)?p[t[2]]:max(p[t[0]],p[t[1]]);
          }
        }
        best=max(best,max(val[0],val[1]));
      }
    }
    return best;
  }
};
} // namespace Shared38
