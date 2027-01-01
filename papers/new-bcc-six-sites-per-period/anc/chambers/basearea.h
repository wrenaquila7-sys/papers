#include "orim.h"
constexpr int N=7;
#include "../sections/columns/minors.h"
using Z=complex<double>;
struct Herm{
 using Vec=array<int,N>;
 struct Cost{M e;int price,B,wt;int j=0,b=0,k=0,c=0;};
 vector<Cost> proposals;
 int d,angle;
 Vec delta[45];
 Entry a[N][N]={};
 int C=0,B=0;
 void wedge(Vec x,Vec y,int sign){
    for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)
       a[i][j].b+=sign*(x[i]*y[j]-x[j]*y[i]);
 }
 void add(int i,int w){
    auto &z=delta[i];
    for(int l=0;l<d;l++)if(z[l])for(int j=l;j<d;j++)a[l][j].a+=w*z[l]*z[j];
 }
 void put(Cost c,int repeat){
    C+=repeat*c.price;B+=repeat*c.B;
    FOR(t,c.e)add(lo(t),repeat*c.wt);add(c.j,c.b*repeat);add(c.k,c.c*repeat);
 }
 void opt(M e,int cost,int beta=0,int weight=1,int use=0){
    Cost c{e,cost,beta,weight};proposals.push_back(c);if(use)put(c,use);
 }
 void seam(M f,M sides){
    int x=lo(f^sides),y=lo(sides),z=lo(sides&(sides-1));
    for(int s=3;s<=6;s++)for(int u=1;u+1<s;u++)for(int v=1;u+v<s;v++){
      int w=s-u-v;
      proposals.push_back({bit(x),s*s,u*s,v*w,y,u*v,z,u*w});
    }
 }
 bool solve(int maxiter=120){
    if(!B)return false;
    for(int k=0;k<=maxiter;k++){
       assert(C>0&&C<=50000&&B>0&&B<=50000&&angle>0);
       I p=I(2000)*C*C*C,k0=I(4096)*27*angle*angle*B;
       V t=(p+k0-1)/k0,u;
       if(t>4096)return false;
       Entry copy[N][N];memcpy(copy,a,sizeof a);
       for(int i=0;i<d;i++)for(int j=i;j<d;j++)
          assert(abs(a[i][j].a)<(1LL<<40)&&abs(a[i][j].b)<(1LL<<40));
       try{if(minors(copy,d,t,u)>0)return true;}catch(int){return false;}
       Z h[N][N]={},z[N]={};double w=sqrt(double(t));
       for(int i=0;i<d;i++)for(int j=i;j<d;j++){
          h[i][j]=Z(a[i][j].a,w*a[i][j].b);h[j][i]=conj(h[i][j]);
       }
       int l=0;
       for(;l<d;l++){
          if(real(h[l][l])<=1e-8)break;
          for(int i=l+1;i<d;i++)for(int j=l+1;j<d;j++)h[i][j]-=h[i][l]*h[l][j]/h[l][l];
       }
       if(l==d)return false;
       z[l]=1;
       for(int i=l-1;i>=0;i--)for(int j=i+1;j<=l;j++)z[i]-=h[i][j]*z[j]/h[i][i];
       double H=0;
       for(int i=0;i<d;i++)for(int j=i;j<d;j++)
           H+=a[i][j].a*(1+(i!=j))*real(conj(z[i])*z[j]);
       int pick=-1;double best=0;
       double wt[45]={};M used=0;
       for(int i=0;i<int(proposals.size());i++){
          auto v=proposals[i];double A=0;
          FOR(t,v.e){
             int r=lo(t);
             if(!(used&bit(r))){
                Z y=0;
                for(int j=0;j<d;j++)y+=double(delta[r][j])*z[j];
                used|=bit(r);wt[r]=norm(y);
             }
             A+=wt[r]*v.wt;
          }
          if(v.b){
             auto ensure=[&](int r){
                 if(used&bit(r))return;
                 Z y=0;for(int j=0;j<d;j++)y+=double(delta[r][j])*z[j];
                 used|=bit(r);wt[r]=norm(y);
             };
             ensure(v.j);ensure(v.k);
             A+=v.b*wt[v.j]+v.c*wt[v.k];
          }double y=(A/H+.5*v.B/B)/v.price;
          if(y>best)best=y,pick=i;
       }
       if(pick<0||best*C<1.49)return false;
       auto v=proposals[pick];
       put(v,k<8?max(1,16/v.price):1);
    }
    return false;
 }
};
struct Area:Orient{
    int projectMode=0;
    Herm::Vec rowAt(int c,int p){
       Herm::Vec z={};
       if(c>0)z[c-1]=1;
       int x=H(p),y=V(p);
       if(projectMode==2){z[colors-1]=x;z[colors]=y;}
       if(projectMode==1)z[colors-1]=x;
       if(projectMode==3)z[colors-1]=y;
       return z;
    }
    int correction(int p){
       if(rank!=1)return 0;
       int a=V(dir)?V(p):H(p),d=V(dir)?V(dir):H(dir);
       return (a-(a%abs(d)+abs(d))%abs(d))/d*dir;
    }
    void initArea(Herm &f,M wall,int w){
       projectMode=0;
       int z=0;
       for(int i=0;i<n;i++)if(a[i].l){
          int p=a[i].l;
          if(!z)projectMode=X(p)?1:3,z=p;
          if(X(p)*Y(z)!=Y(p)*X(z))projectMode=2;
       }
       f.d=colors-1+(projectMode==2?2:!!projectMode);
       f.angle=nc+colors-w+2*rank-2;
       assert(0<f.angle&&f.angle<=12&&f.d<=7);
       for(int i=0;i<n;i++){
          auto e=a[i];auto x=rowAt(e.a,0),y=rowAt(e.b,pack(X(e.l),Y(e.l)));
          for(int j=0;j<f.d;j++)f.delta[i][j]=y[j]-x[j];
       }
       auto addside=[&](int i,M sets){
          int k=lo(sets),s=0;auto e=a[i];
          for(int t:fNo[k])if(F[t]&bit(i)){
             s=signs[t];
             for(int v=e.a+1;v<e.b;v++)if(inc[v]&F[t])s=-s;
             break;
          }
          assert(s!=0);
          int p=place(k,e.a),q=place(k,e.b);
          auto x=rowAt(e.a,p),y=rowAt(e.b,q);
          f.wedge(x,y,s);
          if(rank==1){
             f.wedge(rowAt(0,correction(p)),x,s);
             f.wedge(rowAt(0,correction(q)),y,-s);
          }
       };
       FOR(t,wall){
          int i=lo(t);addside(i,group[i]);
          if(twice&bit(i))addside(i,(sel&by[i])^group[i]);
       }
    }
    bool solve(M wall,M db,int w){
       Herm f;
       initArea(f,wall,w);
       for(int i=0;i<n;i++){
          f.opt(bit(i),4,db&bit(i)?1:0,1,1);
          if(wall&bit(i)){
            f.opt(bit(i),8,4,2);
            f.opt(bit(i),16,12,3);
            f.opt(bit(i),9,6,2);
            f.opt(bit(i),25,15,6,1);
          }
       }
       FOR(t,sel){
          int i=lo(t);f.opt(Q[i],16,odd&bit(i)?0:3,1,1);
       }
       for(int j=0;j<m;j++)if(faces[j]&sel)f.opt(F[j],9);
       return f.solve();
    }
    bool compareNow(M wall,M db,int star,int w)override{
       if(rank<2&&solve(wall,db,w))return false;
       return Orient::compareNow(wall,db,star,w);
    }
};

