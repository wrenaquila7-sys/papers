using V=int;
int x(int v){return ((v+32)&63)-32;}
int y(int v){return (v-x(v))/64;}
int z(int){return 0;}
#include "../rainbow/exact.h"

bool verify(M E,M U,M D,int n,const int*L,const double*w,double sum,double rho,double C){
   if(!(0<=rho&&rho<.999&&sum>0))return false;
   int map[5]={0,1,2,3,4};
   int weights[40]={};
   long long t=0,u=0,v=0;
   for(int i=0;i<n;i++){
      int j=L[i],h=weight(12000*w[i]/sum);
      if(!h)continue;
      int r=map[a[j]],s=map[b[j]];
      for(int k=0;k<5;k++)if(map[k]==r)map[k]=s;
      weights[j]=h;t+=h;
      if(U&B(j))u+=h;
      else if(D&B(j))v+=h;
   }
   if(!t)return false;
   int k=0;
   for(int i=0;i<5;i++)map[i]=map[i]==i?0:++k;
   Matrix A{k};
   FOR(f,E){
      int j=idx(f);
      A.put(map[a[j]],map[b[j]],dx[j]+64*dy[j],weights[j]);
   }
   long long beta=weight(12000*C/(8*sum*(1-rho*rho)));
   if(!beta)return false;
   A.g[k+2][k+2]=beta;
   long long Z=4*beta-u-v;
   A.cost=4*t-3*u-v+4*beta+(Z>u?(u*u+Z-1)/Z:max(0LL,2*u-Z));
   return A.check();
}
