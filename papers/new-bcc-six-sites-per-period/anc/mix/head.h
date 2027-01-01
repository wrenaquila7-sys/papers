#include <bits/stdc++.h>
using namespace std;
using M=uint64_t;
#define FOR(b,s) for(M _##b=(s),b; _##b && ((b=_##b&(-_##b)),true); _##b-=b)
int idx(M b) {return __builtin_ctzll(b);}
int pop(M m){return __builtin_popcountll(m);}
M B(int i){return M(1)<<i;}
constexpr M all=(1ULL<<40)-1;
int a[40],b[40],dx[40],dy[40],site[40][6],pnum[5][5];
M block[10],at[5];
vector<M> tri,quad;
int wid;
void gen(int mask,int c,M t,int *x,int *y){
  if(c==5){
     if(pop(mask)==3)tri.push_back(t);
     if(pop(mask)==4)quad.push_back(t);
     return;
  }
  if(!(mask>>c&1)){gen(mask,c+1,t,x,y);return;}
  int k=idx(mask);
  if(k==c){x[c]=y[c]=0;gen(mask,c+1,t,x,y);return;}
  FOR(f,at[k]&at[c]){
     M u=t|f;
     x[c]=dx[idx(f)];y[c]=dy[idx(f)];
     for(int i=k+1;i<c;i++)if(mask>>i&1){
       M found=0;
       FOR(g,at[i]&at[c]){
         int j=idx(g);
         if(x[c]-x[i]==dx[j] && y[c]-y[i]==dy[j])found=g;
       }
       if(!found){u=0;break;}
       u|=found;
     }
     if(u)gen(mask,c+1,u,x,y);
  }
}
void init(){
   ifstream f("w.txt");
   for(int r=0;r<=wid;r++)for(int e=0;e<40;e++) f>>dx[e]>>dy[e];
   assert(f);
   for(int i=0;i<40;i++)assert(abs(dx[i])<=2 && abs(dy[i])<=1);
   int k=0;
   for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
      pnum[i][j]=pnum[j][i]=k;
      block[k]=15*B(4*k);
      at[i]|=block[k];at[j]|=block[k];
      for(int c=0;c<4;c++){
         int e=4*k+c;
         a[e]=i;b[e]=j;
         if(i)site[e][i-1]=-1;
         site[e][j-1]=1;
         site[e][4]=dx[e];site[e][5]=dy[e];
      }
      k++;
   }
   int x[5],y[5];
   for(int mask=0;mask<32;mask++)if(pop(mask)==3||pop(mask)==4)gen(mask,0,0,x,y);
}
#include "exact.h"
long long queries,its;
int itmax=24;
double W=14.310835055998654;
bool dual(M e,M u,M d,int *wout=nullptr,double*margin=nullptr){
   // Floating point proposes multipliers only. verify() proves the bound.
   queries++;
   int L[40],n=0;
   FOR(i,e)L[n++]=idx(i);
   double w[40],p=0;
   for(int i=0;i<n;i++)w[i]=1;
   double bound=1.;
   for(int it=0;it<itmax;it++){
      its++;
      double beta=0,z=0,v=0,wtotal=0;
      double g[6][6]={},y[6][6]={};
      for(int i=0;i<n;i++){
         int j=L[i];
         wtotal+=w[i];
         if(B(j)&u)z+=w[i];
         else if(B(j)&d)v+=w[i];
         for(int k=0;k<6;k++)if(site[j][k])for(int h=0;h<=k;h++)g[k][h]+=w[i]*site[j][k]*site[j][h];
      }
      double det=1;
      for(int k=0;k<6;k++){
         if(k==4)det=1;
         if(g[k][k]<1e-15){
           if(k>=4)return false;
           g[k][k]=1;
         }
         y[k][k]=1;
         det*=g[k][k];
         for(int h=k+1;h<6;h++){
            double f=g[h][k]/g[k][k];
            for(int l=h;l<6;l++)g[l][h]-=f*g[l][k];
            for(int l=0;l<=k;l++)y[h][l]-=f*y[k][l];
         }
      }
      double cb=4*wtotal-3*z-v;
      double r=0;
      if(z){
        double lo=0,hi=1;
        for(int i=0;i<18;i++){
           r=(lo+hi)/2;
           if(r*(cb+2*z*r+(z+v)*r*r)>2*(1-r*r)*(z+(z+v)*r))hi=r;
           else lo=r;
        }
      }
      double C=cb+2*z*r+(z+v)*r*r, H=2*sqrt(1-r*r);
      bound=H*C/2/sqrt(det);
      if(bound<W-1e-7)return verify(e,u,d,n,L,w,wtotal,r,C);
      double maxq=0;
      for(int i=0;i<n;i++){
         int j=L[i]; double f=0;
         for(int k=4;k<6;k++){
            double l=0;for(int t=0;t<=k;t++)l+=y[k][t]*site[j][t];
            f+=l*l/g[k][k];
         }
         double cost=(B(j)&u)?(1+r)*(1+r):(B(j)&d)?3+r*r:4;
         double q=f*C/2/cost;
         if(q>maxq)maxq=q;
         w[i]*=max(.02,q);
      }
      if(bound>W*maxq+1e-6)return false;
   }
   return false;
}
