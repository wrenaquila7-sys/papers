using Big=__int128;
struct BE{Big a,b;};
Big times(Big x,Big y){Big t;if(__builtin_mul_overflow(x,y,&t))abort();return t;}
Big sum(Big x,Big y){Big t;if(__builtin_add_overflow(x,y,&t))abort();return t;}
Big detBig(BE (&a)[N][N],int n,int t,Big *pen=nullptr){
   BE d[1<<N]={};d[0]={1,0};
   for(int m=1;m<(1<<n);m++){
      int row=popcount(unsigned(m))-1,s=row&1?-1:1;
      for(int h=m;h;h&=h-1){
         int i=countr_zero(unsigned(h));
         auto [x,y]=a[min(i,row)][max(i,row)];
         if(i<row)y=-y;
         if(x||y){
            auto [u,v]=d[m^(1<<i)];
            d[m].a=sum(d[m].a,sum(times(x*s,u),times(-y*s*t,v)));
            d[m].b=sum(d[m].b,sum(times(y*s,u),times(x*s,v)));
         }
         s=-s;
      }
      if((m&(m+1))==0){assert(!d[m].b);if(d[m].a<=0)return 0;}
   }
   if(pen)*pen=d[(1<<(n-1))-1].a;
   return d[(1<<n)-1].a;
}
long long proved=0,denied=0,imax=0;
struct Timed{
 int g[N][N]={},C=0;
 struct Tet{int v[4],b[4];};
 vector<Tet> L;
 void record(int t,int used,int i){
   Tet x;int n=0;assert(popcount(unsigned(t))==4-(i>=0));
   for(int h=t;h;h&=h-1){
      int j=low(h);x.v[n]=j;x.b[n++]=used>>j&1;
      if(j==i){x.v[n]=j;x.b[n++]=1;}
   }
   assert(n==4);L.push_back(x);
 }
 void put(Tet x,int m,int k){
    int w=popcount(unsigned(m));C+=k*w*w;
    for(int i=0;i<4;i++)if(m>>i&1)for(int j=0;j<i;j++)if(m>>j&1){
       int v[N]={};
       if(x.v[i])v[x.v[i]-1]++;
       if(x.v[j])v[x.v[j]-1]--;
       v[N-1]=x.b[i]-x.b[j];
       for(int a=0;a<N;a++)if(v[a])for(int b=0;b<N;b++)g[a][b]+=k*v[a]*v[b];
    }
 }
 bool exact(int t){
    assert(C>0&&C<=8192&&t>0&&t<1000000);
    BE a[N][N]={};
    for(int i=0;i<N;i++)for(int j=i;j<N;j++)a[i][j].a=g[i][j];
    Big h,l=detBig(a,N,0,&h);assert(l>0&&h>0);
    if(times(l,Big(4096*27*RR)*t)<times(h,Big(500)*C*C*C))return false;
    for(int i=0;i<N;i++)for(int j=i;j<N;j++)a[i][j]={g[i][j],j==i+1};
    return detBig(a,N-1,t)>0;
 }
#include "smooth.h"
#include "rich.h"
};
