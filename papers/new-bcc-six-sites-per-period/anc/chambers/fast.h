#include "eq.h"
constexpr int U=128;
int X(int d){return ((d+64)&127)-64;}
int Y(int d){return (d-X(d))/128;}
int directions[7]={1,U+1,U,-1,-U-1,-U,0};
int indexof(int d){for(int i=0;i<7;i++)if(directions[i]==d)return i;return -1;}
int act(int k,int d){
   int c=directions[k%6],e=directions[(k+((k<6)?2:4))%6];
   return c*X(d)+e*Y(d);
}
using Code=array<uint16_t,15>;
struct Hash{
  size_t operator()(const Code& c) const{
     uint64_t a=233;
     for(int x:c)a=(a^x)*2654435761ULL;
     return a;
  }
};
struct Group{
   int n=0,a[3];
   int *begin(){return a;}int *end(){return a+n;}
   bool has(int v){for(int x:*this)if(v==x)return true;return false;}
   bool fits(int v){
      if(!n||has(v))return true;
      if(n==3)return false;
      for(int x:*this)if(indexof(v-x)<0)return false;
      return true;
   }
};
struct Desc{
   int n=0,ne=0;
   Group e[6][6];
   void insert(int i,int j,int w){
      auto &p=e[i][j],&q=e[j][i];
      assert(i!=j&&p.fits(w)&&!p.has(w)&&abs(X(w))<20&&abs(Y(w))<20);
      p.a[p.n++]=w;q.a[q.n++]=-w;
      n=max({n,i+1,j+1});ne++;
   }
   void undo(int i,int j){e[i][j].n--;e[j][i].n--;ne--;}
   void seed(){for(int i=0;i<4;i++)for(int j=0;j<i;j++)insert(j,i,0);}
   Code convert(int *p,int d){
      int g[6]={};int ix[6];
      for(int i=0;i<n;i++)ix[p[i]]=i;
      int avail=1;
      for(int r=0;r<n-1;r++){
        int j=0;bool ok=false;
        for(int k=1;k<n;k++)if(!(avail>>k&1)){
          for(int l=0;l<n;l++)if((avail>>l&1)&&e[p[l]][p[k]].n){
             auto &a=e[p[l]][p[k]];
             int z=INT_MAX;
             for(int v:a)z=min(z,act(d,v));
             g[k]=g[l]+z;avail|=1<<k;ok=true;break;
          }
          if(ok)break;
        }
        assert(ok);
      }
      Code c={};
      for(int i=1;i<n;i++)for(int j=0;j<i;j++){
         auto &a=e[p[j]][p[i]];
         if(!a.n)continue;
         int w=INT_MAX,b=0;
         for(int v:a)w=min(w,act(d,v));
         for(int v:a)if(act(d,v)!=w){
             int h=indexof(act(d,v)-w);assert(0<=h&&h<3);b|=1<<h;
         }
         int l=w+g[j]-g[i];
         assert(abs(X(l))<31&&abs(Y(l))<31);
         c[i*(i-1)/2+j]=((b+1)<<12)|((X(l)+31)<<6)|(Y(l)+31);
      }
      return c;
   }
   Code canon(){
      int p[6];long long inv[6]={};
      iota(p,p+n,0);
      for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)inv[i]+=1<<(5*e[i][j].n);
      long long a[6];copy_n(inv,n,a);
      for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)inv[i]+=e[i][j].n*a[j]*1024;
      auto cmp=[&](int i,int j){return inv[i]!=inv[j]?inv[i]>inv[j]:i<j;};
      sort(p,p+n,cmp);
      int ends[6],m=0,st[6];
      for(int i=0,j=0;i<n;i=j){
          j=i+1;while(j<n&&inv[p[j]]==inv[p[i]])j++;
          if(j>i+1)st[m]=i,ends[m++]=j;
      }
      Code best;best.fill(65535);
      while(true){
          int c=-1;
          for(int i=1;i<n&&c<0;i++)for(int j=0;j<i;j++)if(e[p[j]][p[i]].n==2){
            auto &a=e[p[j]][p[i]];
            c=indexof(a.a[0]-a.a[1]);break;
          }
          if(c<0){for(int d=0;d<12;d++)best=min(best,convert(p,d));}
          else{
             for(int h=0;h<=3;h+=3){
                best=min(best,convert(p,(6-c+h)%6));
                best=min(best,convert(p,6+(c+h)%6));
             }
          }
          int i=0;
          while(i<m&&!next_permutation(p+st[i],p+ends[i]))i++;
          if(i==m)break;
      }
      return best;
   }
   void decode(Code c){
      assert(n==0);
      for(int i=1;i<6;i++)for(int j=0;j<i;j++){
         int t=c[i*(i-1)/2+j];if(t){
             int l=((t>>6)&63)-31+128*((t&63)-31);
             insert(j,i,l);
             for(int k=0;k<3;k++)if(((t>>12)-1)>>k&1)insert(j,i,l+directions[k]);
         }
      }
   }
   template<typename F> void visit(F &&f){
     for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
       for(int v:e[i][j])for(int w:e[i][k])if(e[j][k].has(w-v))f(i,j,k,v,w);
     }
   }
   template<typename F> void more(F &&f){
      unordered_set<M> done;
      visit([&](int i,int j,int k,int v,int w){
        for(int r=0;r<=min(5,n);r++)if(r!=i&&r!=j&&r!=k){
          int pre=n;
          auto trial=[&](int x){
              auto &a=e[i][r],&b=e[j][r],&c=e[k][r];
              if(!a.fits(x)||!b.fits(x-v)||!c.fits(x-w))return;
              bool u=!a.has(x),t=!b.has(x-v),z=!c.has(x-w);
              if(!u&&!t&&!z)return;
              M key=0;
              auto enc=[&](int a,int l){
                  int s=a,t=r;
                  if(a>r){swap(s,t);l=-l;}
                  assert(abs(X(l))<31&&abs(Y(l))<31);
                  key=(key<<18)+((s*6+t)<<12)+((X(l)+31)<<6)+Y(l)+31;
              };
              if(u)enc(i,x);if(t)enc(j,x-v);if(z)enc(k,x-w);
              if(!done.insert(key).second)return;
              if(u)insert(i,r,x);
              if(t)insert(j,r,x-v);
              if(z)insert(k,r,x-w);
              f();
              if(z)undo(k,r);
              if(t)undo(j,r);
              if(u)undo(i,r);
              n=pre;
          };
          if(r==n){trial(0);continue;}
          int p;
          if(e[i][r].n)p=e[i][r].a[0];
          else if(e[j][r].n)p=e[j][r].a[0]+v;
          else {assert(e[k][r].n);p=e[k][r].a[0]+w;}
          for(int h:directions)trial(p+h);
        }
      });
   }
};
