#pragma once
// Based on the independent branch cap_line.hpp. The edge order is
// permuted, and here we support the RAW upper area, not its quotient by v.
// Two low angles, each with the single low direction 01, all four legs >= 1.
// Replace c=1/(2 R) by sqrt(2/3) before differentiating the area upper bound.
struct CapWing {
    I r,L,h,t,p;
    bool make(I s,I x,I y,I len){
        I R=x-sq(s+x-y)/(4*s);
        if(R.l<Q/4)return false;
        r=root(R);
        L=(x+y-s)/(2*r);
        if(L.l<Q/4)return false;
        I H=sq(L)+s-1;
        if(H.l<Q/64)return false;
        h=root(H);
        t=(1-len)/(L+h);
        p=(s+x-y)/(2*s);
        return t.l>=0 && t.r<Q;
    }
    void diff(int axis,int leg0,I len,I &dr,I &dt)const{
        int i=int(axis==leg0),j=int(axis==leg0+2),k=int(axis==0);
        I dR=i*(1-p)+j*p-k*p*(1-p);
        // For the second leg the derivative of r^2 is p.
        dr=dR/(2*sq(r)); // dr denotes d(log r).
        I dL=I(i+j-k)/(2*r)-L*dr;
        dt=(k*(sq(t)-1)/(2*len)-2*t*dL)/(2*h);
    }
};
struct CapState {
    CapWing wing0,wing1;
    I len,W,P,C,Z0,v,den,B,q,H,coef,area,cost;
    bool make(const Vec &s,I volume,I normal){
        len=root(s[0]);v=volume;
        if(s[0].l<Q/4 || s[0].r>=Q || v.l<Q/8)return false;
        for(int i=1;i<=4;++i)if(s[i].l<Q)return false;
        if(!wing0.make(s[0],s[1],s[3],len)||!wing1.make(s[0],s[2],s[4],len))return false;
        W=len*wing0.r*wing1.r;
        P=wing0.t*wing1.t;
        C=normal/(2*len*W);
        Z0=W+P*normal/(2*len);
        if(Z0.l<Q/16)return false;
        den=(1+sq(wing0.t))*(1+sq(wing1.t));
        B=(sq(wing0.t-wing1.t)+2*P*(1-C))/den;
        if(B.l<=0 || 3*B.r>=Q-Q/32)return false;
        q=root(B);
        H=root(rat(1,3)-B);
        I c=root(rat(2,3));
        I segment=2*(at2(c*q,H)-c*at2(q,H));
        area=2*at2(P*v,Z0)-segment;
        cost=2*mu*area;
        coef=c*q/((1-B)*H);
        return true;
    }
    I partial(int j,const Vec &s,I Nopp)const{
        I dN;
        if(j==0)dN=(s[1]+s[2]+s[3]+s[4])/2-s[0]-s[5];
        else if(j==5)dN=-s[0];
        else{
            int a=(j==1||j==3)?2:1,b=a+2;
            dN=(s[0]+(j<=2?s[b]-s[a]:s[a]-s[b]))/2;
        }
        I dv=Nopp/(4*v);
        I dr0,dr1,dt0,dt1;
        wing0.diff(j,1,len,dr0,dt0);
        wing1.diff(j,2,len,dr1,dt1);
        I ds=j==0?inv(2*s[0]):I();
        I logW=ds+dr0+dr1;
        I dC=dN/(2*len*W)-C*(ds+logW);
        I a=wing0.t,b=wing1.t;
        I dP=dt0*b+a*dt1;
        I dB=2*((a-C*b)*dt0+(b-C*a)*dt1-P*dC)/den
              -2*B*(a*dt0/(1+sq(a))+b*dt1/(1+sq(b)));
        I dangle=2*(W*v*(dP-sq(P)*dC)+Z0*P*(dv-v*logW))/(sq(Z0)+sq(P*v));
        return 2*mu*(dangle-coef*dB);
    }
};



struct RawCap38 {
   Z slope[6]{},bias=0;
   inline static Z calls=0,passes=0;
   bool init(const Box&b,const Cost&c){
      // Cap formulas in order 01 02 03 12 13 23.
      constexpr int perm[]={0,2,4,5,3,1};
      Vec s,x,m;
      for(int j=0;j<6;j++){
         int k=perm[j];
         s[j]=I(b.l[k],b.r[k]);m[j]=x[k]=one(b.x[k]);
      }
      CapState all,mid;
      if(!all.make(s,c.V,c.N[0]))return false;
      I n=part(m[0]*(m[1]+m[2]+m[3]+m[4]-m[0]-2*m[5])-(m[1]-m[3])*(m[2]-m[4]),2);
      if(!mid.make(m,root(volume2(x)),n))return false;
      bias=mid.cost.r;
      for(int j=0;j<6;j++){
         int k=perm[j];
         I d=all.partial(j,s,c.N[k^1]);
         Z g=cast((W(d.l)+d.r)/2);
         slope[k]=g;
         bias+=((d-one(g))*(s[j]-m[j])).r;
      }
      ++calls;return true;
   }
   Z charge(const V&v,const V&x)const{
      Z val=bias;
      for(int j=0;j<6;j++)val+=cm(slope[j],v[j]-x[j]);
      return val;
   }
};
