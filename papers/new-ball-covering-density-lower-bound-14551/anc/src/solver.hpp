#include "plateau.hpp"
namespace Proof37{
#if P03_ENGINE >= 2
#include "shared.hpp"
#include "height38.hpp"
#include "flatx.hpp"
#if P03_ENGINE == 3
#include "linkvol.hpp"
#endif
constexpr Z vmin=Q*(DOMAIN38==490484?1076:1949)/100000;
#else
constexpr Z vmin=Q/100;
#endif
constexpr int Hnum=Domain38::threshold,Hden=1000;
I testH(Z x,Z y,Z z){
 I u=root(one(x)*one(y));
 return Hden*one(z)*u-Hnum*(2*u+one(x+y-z));
}
int faceKind(const Box&b,int j){
 int k[3];for(int i=0;i<3;i++)k[i]=inc[j][i]^1;
 int ans=2;
 for(int i:k){if(b.r[i]<=low||32*b.l[i]>42*Q)return 1;if(b.l[i]<low||b.r[i]>high)ans=3;}
 for(int i=0;i<3;i++){
    int e=k[i],f=k[(i+1)%3],g=k[(i+2)%3];
    if(testH(b.r[f],b.r[g],max(low,b.l[e])).l>0)return 1;
    if(ans==2&&testH(b.l[f],b.l[g],b.r[e]).r>=0)ans=3;
 }
 return ans;
}
unsigned setFaces(const Box&b,int k,const Cost&c){
 if(k>=2)return 1;
 unsigned masks=k?257:65535;
 if(c.V.r<vmin)masks=1;
 for(int i=k?3:0;i<4;i++){
   int x=faceKind(b,i);
   unsigned a[4]={0xAAAA,0xCCCC,0xF0F0,0xFF00};
   if(x==1)masks&=~a[i];
   if(x==2)masks&=a[i];
 }
 return masks;
}
int cfg(int i,int j){return (::a[i]==j||::b[i]==j);}
bool sortBox(Box&b,int k){
 auto leq=[&](int i,int j){
    b.r[i]=min(b.r[i],b.r[j]);b.l[j]=max(b.l[j],b.l[i]);
 };
 if(k==1){leq(0,2);leq(2,5);leq(0,2);}
 if(k!=1){for(int i=3;i<6;i++)leq(2,i);}
 if(k==0){leq(0,1);leq(0,2);}
 for(int i=0;i<6;i++)if(b.l[i]>=b.r[i])return false;
 return prepare(b);
}
bool extraRad(const Box&b,const Cost&c){
 Vec u,h;
 for(int i=0;i<6;i++){u[i]=one(b.x[i]);h[i]=I(b.l[i],b.r[i]);}
 I A=u[0]*u[1],B=u[2]*u[3],C=u[4]*u[5];
 I J=4*A*B-sq(A+B-C)-6*volume2(u);
 if(J.l<=0)return false;
 I M=h[0]*h[1]+h[2]*h[3]+h[4]*h[5];
 Z err=0;
 for(int i=0;i<6;i++){
    I d=2*h[i^1]*(M-2*h[i]*h[i^1])-3*c.N[i^1];
    err+=cm(magnitude(d),b.r[i]-b.x[i]);
 }
 return J.l>err;
}
// Face transfer for crosses between an isolated pair and two G sites.
// Positive amounts are payments, negative amounts are receipts.
struct FaceExchange {
    I before;
    FaceExchange(const Box &b,const Cost &c,int kind):before(gb){
#ifdef EXTENDED_RECEIPT
        if(!kind||(kind==3&&(markedMode==1||b.l[0]<3*(Q/8))))return;
        auto positive=[&](int i){ return fm(2*root(one(b.l[i])).l,c.V.l); };
        auto fits=[&](int i){ return 3*c.N[i].l+positive(i)>0; };
        if(kind==3&&c.N[0].r>=positive(0))return;
#else
        if(!kind||(kind==3&&markedMode!=2))return;
#endif
        auto fee=[&](int i,int l,int r){
            Z lower=50*step,cut=66*step,top=80*step;
            if(kind==3){
                if(b.l[i]<lower||b.r[i]>cut||b.l[l]<cut||b.l[r]<cut||b.r[l]>top||b.r[r]>top)return Z(0);
#ifdef EXTENDED_RECEIPT
                if(!fits(l)||!fits(r))return Z(0);
#else
                if(c.N[l].l<=0||c.N[r].l<=0)return Z(0);
#endif
            }else{
                if(b.r[i]<lower||b.l[i]>cut||b.r[l]<cut||b.r[r]<cut||b.l[l]>top||b.l[r]>top)return Z(0);
            }
            auto sq=[&](int t){return I(b.l[t],b.r[t]);};
            I raw=rat(3,100)*(sq(l)+sq(r)+part(5*sq(i),8)-rat(177,64));
            I peak=rat(32,10000);
            return kind==3?clamp(raw.l,Z(0),peak.l):clamp(raw.r,Z(0),peak.r);
        };
        if(kind==3){
            Z v=fee(1,2,4)+fee(1,3,5);
            if(v&&c.V.r>0)gb=gb-one(floorq(W(v)*Q,c.V.r));
        }else{
            Z v=kind==1?max({fee(0,3,4),fee(2,1,4),fee(5,1,3)}):fee(1,2,4)+fee(1,3,5);
            // Every nonzero payer has a geometrically strong BGG face.
            if(v)gb=gb+one(ceilq(W(v)*Q,max(c.V.l,Q/128)));
        }
    }
    ~FaceExchange(){gb=before;}
};

struct Search {
 int kind;
 Z nodes=0,excluded=0,simple=0,full=0,tight=0,smooth=0;
 int depth=0;
 // Returns true for a certified leaf, false with split>=0 for an internal node.
 [[gnu::noinline]] bool leaf(Box& b,int d,int& split){
   nodes++;depth=max(d,depth);split=-1;
   if(!sortBox(b,kind)){excluded++;return true;}
   Plane plane(b.x);
   if(plane.lower(b)>0||!faces(b)){excluded++;return true;}
   I H=hi(part(one(min(6*Q,b.totalHi)),6));
   Z G=(g0/(H*root(H))).l;
   Tangent T;bool tangent=T.init(b);if(tangent)G=max(G,T.lower(b,plane));
   Cost c;
   if(c.eval(b,G,kind==3?0:-1)||extraRad(b,c)){excluded++;return true;}
#if P03_ENGINE == 3
   if(kind==0&&!LinkVolume38::trial(b,c)){excluded++;return true;}
#endif
   FaceExchange exchange(b,c,kind);
   unsigned m=setFaces(b,kind,c);
   if(!m){excluded++;return true;}
   Rates r;
   Z price=0;
   for(int i=0;i<6;i++){
      if(kind==1&&cfg(i,3))continue;
      if(kind>=2&&i!=1)continue;
      unsigned opts=0;
      for(unsigned u=m;u;u&=u-1)opts|=1u<<flags(countr_zero(u),i);
      auto &s=r.side[i];s.init(b,c,i,opts,vmin);
      Z p=dead;
      for(unsigned u=opts;u;u&=u-1)p=max(p,s.sup[countr_zero(u)]);
      price+=p;
   }
   if(kind==0&&G>gb.r+price){simple++;return true;}
#if P03_ENGINE >= 2
   Z h=dead,hA=dead;
#else
   Z h=dead;
#endif
   for(unsigned u=m;u;u&=u-1)h=max(h,r.upper(countr_zero(u),kind));
#if P03_ENGINE >= 2
   if(kind<=1&&m!=1&&c.V.l<Q/6&&b.width<=Q/16){
      Cost restricted=c;
      if(!Shared38::refineV(b,restricted)){excluded++;return true;}
      Z VL=Height38::apply(b,restricted,m,vmin);
      if(!m){excluded++;return true;}
      if(kind!=0||G<=gb.r+h){
        Z best=dead;
        if(m!=1){
           hA=Shared38::Bounds().upper(r,restricted,kind,m&~1u,VL);
           best=hA;
        }
        if(m&1)best=max(best,r.upper(0,kind));
        if(best<h){++Shared38::helped;h=best;}
      }
   }
#endif
   if(kind==0){
      if(G>gb.r+h){full++;return true;}
#if P03_ENGINE >= 2
      if(tangent&&(m&1)&&(m==1||(hA>dead&&G>gb.r+hA))&&b.width<=Q/8){
#else
      if(tangent&&m==1&&b.width<=Q/8){
#endif
         if(c.V.l<Q/12){
            FineTangent f;if(f.init(b)&&f.lower(b,plane)>T.lower(b,plane))T=f;
         }
         if(plateau(b,plane,c,r,T,G)){tight++;return true;}
      }
   }else if(c.due<inf){
      int mask=kind==1?8:3;
      Z left=fm(slope.l,G),right=gb.r+h+c.due;
#if P03_ENGINE >= 2
      Z paid=0,lowX=inf,highX=0;
#endif
      Z extra=0;
      for(int j=0;j<4;j++)if(!(mask>>j&1))extra+=fm(max(Z(0),mu.l-budget.r),c.vertex[j]);
#if P03_ENGINE >= 2
      paid=left+extra;
#endif
      if(left+extra>right){full++;return true;}
      if(b.width<=Q/2){
        Weighted w;
        Z tail=INT64_MIN;
        if(w.init(b,1-one(slope.l),budget,mask))tail=w.lower(b,plane);
        for(int k:{-1,7,12}){
           if(k==12&&b.width>Q/20)break;
           Z add=extra,lowcost=0;
           for(int i=0;i<4;i++)if(mask>>i&1){
              TightCone a;a.setup(b,i);a.trial(k);lowcost+=a.low;
#if P03_ENGINE >= 2
              if(kind==1){
                 lowX=min(lowX,a.low);
                 highX=max(highX,a.high);
              }
#endif
              Z q=max({Z(0),a.low<inf?c.vertex[i]-a.low:Z(0),a.high});
              add+=fm(mu.l,q);
           }
#if P03_ENGINE >= 2
           paid=max(paid,left+add);
           if(lowcost<inf&&tail>INT64_MIN)paid=max(paid,left+tail-cm(mu.r,lowcost));
#endif
           if(left+add>right){tight++;return true;}
           if(lowcost<inf&&tail>INT64_MIN&&left+tail>right+cm(mu.r,lowcost)){tight++;return true;}
#if P03_ENGINE >= 2
        }
        if(kind==1&&(m&1)&&c.V.l<Q/6&&b.width<=Q/16&&(m==1||(hA>dead&&paid>gb.r+hA))
          &&FlatX38::test(b,plane,r,paid,lowX,highX)){
            tight++;return true;
#endif
        }
      }
   }
   if(c.V.l>=Q/6&&b.width<=Q/32){
      if(d<=112){
         Z width=0;
         for(int i=0;i<6;i++){
            if((kind==1&&cfg(i,3))||(kind>=2&&i!=1))continue;
            if(b.r[i]-b.l[i]<=width)continue;
            Z knot=clamp(step*((b.x[i]+step/2)/step),low,high);
            if(b.l[i]<knot&&knot<b.r[i]){
                split=i;
                width=b.r[i]-b.l[i];
            }
         }
         if(split>=0){
            Z knot=clamp(step*((b.x[split]+step/2)/step),low,high);
            assert(b.l[split]<knot&&knot<b.r[split]);
            b.x[split]=knot;
            return false;
         }
      }
      int mask=kind==0?0:kind==1?8:3;
      Z low=0;
      for(int i=0;i<4;i++)if(mask>>i&1){
          TightCone a;a.setup(b,i);a.trial(12);low+=a.low;
      }
      if(low<4*Q&&Multilinear().run(b,plane,c,r,m,kind,gb+mu*one(low))){smooth++;return true;}
   }
   if(d>112||b.width<=1){
      printf("failed kind %d mask %u G %.10g charge %.10g due %.10g v %.10g\n",kind,m,double(G)/Q,double(h)/Q,double(c.due)/Q,double(c.V.r)/Q);
      for(auto a:{b.l,b.r}){for(auto w:a)printf("%lld ",(long long)w);puts("");}
      for(auto w:b.x)printf("%.12g ",double(w)/Q);puts("");return false;
   }
   int j=0;
   for(int i=1;i<6;i++)if(b.r[i]-b.l[i]>b.r[j]-b.l[j])j=i;
   if(true){
      Z t=step*((b.x[j]+step/2)/step);
      if(b.l[j]<t&&t<b.r[j])b.x[j]=t;
   }
   assert(b.l[j]<b.x[j]&&b.x[j]<b.r[j]);
   split=j;
   return false;
 }
};
}
