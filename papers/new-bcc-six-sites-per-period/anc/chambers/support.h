#include "fast.h"
struct Label{
   int a,b,l;
};
struct Part{
   Label a[45];
   M adj[6][6]={},inc[6]={};
   int n=0,m=0,q=0;
   M F[256]={},Q[640]={};
   int col[640][6], mask[640];
   int dsu[640]={},u[640]={};
   int find(int i,int j,int l){
      if(j<i)return find(j,i,-l);
      FOR(z,adj[i][j])if(a[lo(z)].l==l)return lo(z);
      return -1;
   }
   void setUp(Desc& b){
       for(int i=1;i<b.n;i++)for(int j=0;j<i;j++)for(int l:b.e[j][i]){
           inc[j]|=bit(n);inc[i]|=bit(n);
           adj[j][i]|=bit(n);adj[i][j]|=bit(n);
           a[n++]={j,i,l};
       }
       b.visit([&](int i,int j,int k,int v,int w){
           assert(m<256);
           M p=bit(find(i,j,v))|bit(find(i,k,w-v+v))|bit(find(j,k,w-v));
           F[m++]=p;
           for(int r=k+1;r<b.n;r++)for(int x:b.e[i][r])
             if(b.e[j][r].has(x-v)&&b.e[k][r].has(x-w)){
                 assert(q<640);
                 Q[q]=p|bit(find(i,r,x))|bit(find(j,r,x-v))|bit(find(k,r,x-w));
                 col[q][i]=0;col[q][j]=v;col[q][k]=w;col[q][r]=x;
                 mask[q]=(1<<i)|(1<<j)|(1<<k)|(1<<r);
                 q++;
             }
       });
   }
   int kind(int &nv){
      int dir=0,seen=0;
      for(int k=0;k<q;k++){
          dsu[k]=k;u[k]=0;
          for(int j=0;j<k;j++)if(pc(Q[k]&Q[j])>=3){
             int i=a[lo(Q[k]&Q[j])].a;
             int p=col[k][i]+u[k]-col[j][i]-u[j];
             if(dsu[k]==dsu[j]){
                if(p){
                   if(!dir)dir=p;
                   else{
                      if(X(dir)*p!=X(p)*dir)return 2;
                      dir=gcd(dir,p);
                   }
                }
             }else{
                int r=dsu[j];
                for(int t=0;t<k;t++)if(dsu[t]==r)dsu[t]=dsu[k],u[t]+=p;
             }
          }
      }
      set<int> ids;
      for(int k=0;k<q;k++){
         if(dsu[k]!=dsu[0])return -1;
         FOR(t,mask[k]){
            int i=lo(t);
            int b=u[k]+col[k][i],x=X(b),y=Y(b);
            if(dir){
               int h=X(dir),l=Y(dir);
               if(l){int t=int(floor(1.*y/l));x-=t*h;y-=t*l;}
               else x=(x%abs(h)+abs(h))%abs(h);
            }
            ids.insert((i+1)*100000+x+256*y);
         }
      }
      nv=ids.size();
      return dir?1:0;
   }
};

