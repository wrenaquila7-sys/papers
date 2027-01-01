#include "support.h"
#include "qcone.h"
using Table=array<array<int,6>,6>;
long long cnt[32]={};
int P[6]={0,1,2,3,4,5};
Table du,X0,Y0;
vector<pair<int,int>> order;
using Type=array<int,10>;
Type strain(const Table&Y,int *p,int sign){
   Type v;int k=0;
   for(int i=1;i<6;i++)for(int j=i+1;j<6;j++)
      v[k++]=sign*(Y[p[0]][p[i]]+Y[p[i]][p[j]]+Y[p[j]][p[0]]);
   return v;
}
set<Type> types;
#include "drich.h"
void prepare(int mode){
   du=patterns[mode];order.clear();X0={};Y0={};
   for(int r=1;r>=0;r--)for(int i=1;i<6;i++)for(int j=i+1;j<6;j++)if(du[i][j]==r)order.push_back({i,j});
   types.clear();
   int p[6];iota(p,p+6,0);
   vector<array<int,6>> aut;
   do{
       bool good=true;for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(du[i][j]!=du[p[i]][p[j]])good=false;
       if(good){aut.emplace_back();copy_n(p,6,aut.back().begin());}
   }while(next_permutation(p,p+6));
   set<Type> seen;
   do{
      for(int mask=0;mask<32;mask++){
         int y[6]={};
         for(int i=1;i<6;i++)y[i]=p[i]-((mask>>(i-1)&1)?6:0);
         Table Y={};
         for(int i=0;i<6;i++)for(int j=0;j<6;j++){
            int t=y[j]-y[i];assert(abs(t)!=6);
            Y[i][j]=int(t< -6)-int(t>6);
         }
         Type v=strain(Y,P,1);
         if(!seen.insert(v).second)continue;
         if(v==Type{})continue;
         v.fill(100);
         for(auto a:aut)for(int d:{1,-1}){
            Type t=strain(Y,a.data(),d);
            int h=0;
            for(int i=1;i<6;i++)for(int j=i+1;j<6;j++,h++)if(du[i][j]<0)t[h]=0;
            v=min(v,t);
         }
         types.insert(v);
      }
   }while(next_permutation(p+1,p+6));
   cout<<"mode "<<mode<<" types "<<types.size()<<" before "<<seen.size()<<endl;
}
struct Bounds{
   int hi[6][6];
   void reset(){for(int i=0;i<6;i++)for(int j=0;j<6;j++)hi[i][j]=i==j?0:10000000;}
   bool cap(int i,int j,int w){
      if(w>=hi[i][j])return true;
      if(w+hi[j][i]<0)return false;
      for(int t=0;t<6;t++){
         int v=hi[t][i]+w;
         if(v>=hi[t][j])continue;
         for(int l=0;l<6;l++)hi[t][l]=min(hi[t][l],v+hi[j][l]);
      }
      return true;
   }
};
#include "yord.h"
int typeNum,bin;
set<Type> done;
struct Link:Test{
    int first[6][6],weight=0;bool accepted=false;
    Edge edge[40];
    void push(int i,int j,int x,int y){
       fill_n(row[n],7,0);edge[n]={i,j,x,y};if(i)row[n][i-1]=-1;
       row[n][j-1]=1;row[n][5]=x;row[n][6]=y;n++;
    }
    void work(){
       for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
          if(du[i][j]<0)continue;
          first[i][j]=first[j][i]=n;
          push(i,j,X0[i][j],Y0[i][j]);
          if(du[i][j])push(i,j,X0[i][j]-1,Y0[i][j]);
       }
       assert(n==marks);
       M all=bit(n)-1;
       if(dual(0,all,all,0,80))return;
       cnt[3]++;accepted=true;
    }
};
#include "broadstar.h"
bool enough(Bounds &u,int i,int j,int a){
    int r=Y0[i][j],t=a*2000+r*bin;
    int maxx=1090+abs(r)*50;
    return u.cap(i,j,maxx-t)&&u.cap(j,i,maxx+t-du[i][j]*2000);
}
void walk(int k,Bounds &u){
   if(k==int(order.size())){
      cnt[1]++;
      if(!done.insert(strain(X0,P,1)).second)return;
      cnt[2]++;Orient p;p.work();if(p.accepted)p.run();
      return;
   }
   auto [i,j]=order[k];int v=Y0[i][j]*bin;
   for(int z=-2;z<=2;z++){
      Bounds a=u;
      if(!enough(a,i,j,z))continue;
      X0[i][j]=z;X0[j][i]=-z;
      walk(k+1,a);
   }
}
void solve(int mode){
   prepare(mode);prep();
   typeNum=0;
   for(auto &v:types){
       int k=0;Bounds y;y.reset();
       for(int i=1;i<6;i++)for(int j=i+1;j<6;j++)Y0[i][j]=v[k++],Y0[j][i]=-Y0[i][j];
       bool ok=true;
       for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(i!=j&&du[i][j]>=0)
          ok&=y.cap(i,j,(du[i][j]?190:483)-1000*Y0[i][j]);
       bool wind=false;for(auto [i,j]:order)if(Y0[i][j]!=0)wind=true;
       if(!ok||!wind)continue;
       for(int i=1;i<6;i++)if(du[0][i]<0)ok&=y.cap(0,i,500)&&y.cap(i,0,500);
       if(!ok)continue;
       done.clear();cnt[0]++;yOrders(y);
       for(bin=-950;bin<1000;bin+=100){
          Bounds a;a.reset();
          for(int i=1;i<6;i++){
             if(du[0][i]<0){assert(a.cap(0,i,1000)&&a.cap(i,0,1000));}
             else assert(enough(a,0,i,0));
          }
          walk(0,a);
       }
       if(++typeNum%5==0)cerr<<mode<<" "<<typeNum<<" "<<cnt[1]<<" "<<cnt[2]<<" "<<cnt[3]<<" "<<1.*clock()/CLOCKS_PER_SEC<<endl;
   }
   for(auto v:cnt)cout<<v<<" ";cout<<clock()*1./CLOCKS_PER_SEC<<endl;
}
int main(int argc,char**argv){
   wallCount=atoi(argv[1]);int d=atoi(argv[2]),b=atoi(argv[3]);
   marks=15+d-b;build(d,b);
   cout<<"parameters "<<wallCount<<" "<<d<<" "<<b<<" profiles "<<patterns.size()<<endl;
   for(int i=0;i<patterns.size();i++)if(argc<5||atoi(argv[4])==i)solve(i);
   assert(!cnt[7]);
}
