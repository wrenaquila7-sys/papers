constexpr int N=8;
#include "minors.h"
using Z=complex<double>;
struct Edge{
  int i,j,d;
  bool operator==(const Edge&x)const=default;
  bool operator<(Edge b)const{return tie(i,j,d)<tie(b.i,b.j,b.d);}
};
Edge edge(int i,int j,int d=0){assert(i!=j);return i<j?Edge{i,j,d}:Edge{j,i,-d};}
struct Cost{
  int c,b;vector<pair<Edge,int>> w;
};
long long fails=0,passed=0;
int most=0;
struct Fit{
  int m,q;
  Entry a[N][N]={};
  int C=0,B=0;
  vector<Cost> opt;
  Fit(int n,int r):m(n),q(r){}
  void wedge(int i,int j,int c){
    if(i==0||j==0||i==j)return;
    if(i<j)a[i-1][j-1].b+=c;
    else a[j-1][i-1].b-=c;
  }
  void add(Edge e,int w){
    auto [i,j,d]=e;
    if(i){a[i-1][i-1].a+=w;a[i-1][j-1].a-=w;}
    a[j-1][j-1].a+=w;
    if(d){
       assert(j<m&&abs(d)<=12);
       if(i)a[i-1][m-1].a-=d*w;
       a[j-1][m-1].a+=d*w;
       a[m-1][m-1].a+=d*d*w;
    }
  }
  void put(const Cost&t,int k=1){
    C+=k*t.c;B+=k*t.b;
    for(auto [e,w]:t.w)add(e,k*w);
  }
  void basic(Edge e,bool wall,bool seed=true,bool twice=false){
    opt.push_back({4,0,{{e,1}}});
    if(wall){
       opt.push_back({8,1024,{{e,2}}});
       opt.push_back({16,3072,{{e,3}}});
       opt.push_back({9,1536,{{e,2}}});
       opt.push_back({25,3840,{{e,6}}});
    }else if(twice)opt.push_back({4,256,{{e,1}}});
    if(seed)put(opt.back(),wall?1:2);
  }
  void triple(Edge x,Edge y,Edge z){
    opt.push_back({9,0,{{x,1},{y,1},{z,1}}});
  }
  void seam(Edge base,Edge x,Edge y){
    for(int s=3;s<=6;s++)for(int u=1;u<s;u++)for(int v=1;u+v<s;v++){
       int w=s-u-v;
       opt.push_back({s*s,256*s*u,{{base,v*w},{x,u*v},{y,u*w}}});
    }
  }
  bool solve(){
    for(int iter=0;iter<=128;iter++){
       assert(C>0&&B>0&&C<20000&&B<20000000);
       I p=I(500)*C*C*C*1024,t0=I(4096)*27*q*q*B;
       V t=(p+t0-1)/t0,u;
       if(t>4096)return false;
       Entry copy[N][N];memcpy(copy,a,sizeof a);
       try{
          if(minors(copy,m,t,u)>0){
             most=max(most,iter);passed++;return true;
          }
       }catch(int){return false;}
       Z h[N][N]={},z[N+1]={};
       double c=sqrt(double(t));
       for(int i=0;i<m;i++)for(int j=i;j<m;j++){
          h[i][j]=Z(a[i][j].a,c*a[i][j].b);
          h[j][i]=conj(h[i][j]);
       }
       int pivot=-1;
       for(int i=0;i<m;i++){
          if(real(h[i][i])<=1e-8){pivot=i;break;}
          for(int j=i+1;j<m;j++)for(int k=i+1;k<m;k++)h[j][k]-=h[j][i]*h[i][k]/h[i][i];
       }
       if(pivot<0)return false;
       z[pivot+1]=1;
       for(int i=pivot-1;i>=0;i--)for(int j=i+1;j<=pivot;j++)z[i+1]-=h[i][j]*z[j+1]/h[i][i];
       double H=0;
       for(int i=0;i<m;i++)for(int j=i;j<m;j++)H+=a[i][j].a*(1+(i!=j))*real(conj(z[i+1])*z[j+1]);
       int pick=-1;double best=0;
       for(int i=0;i<(int)opt.size();i++){
          auto &v=opt[i];
          double A=0;
          for(auto [e,w]:v.w)A+=w*norm(z[e.j]-z[e.i]+double(e.d)*z[m]);
          double r=(A/H+.5*v.b/B)/v.c;
          if(r>best)best=r,pick=i;
       }
       if(pick<0||best*C<1.49)return false;
       auto &v=opt[pick];
       put(v,iter<8?max(1,16/v.c):1);
    }
    return false;
  }
};
