
#include "eq.h"
#include "cylinder.h"
// A pair with m labels and least shift t gets signless integer 16*m+t.
// Least shift on the first cross pair with an edge is normalized to zero.
using Key=array<unsigned char,15>;
int pairs[6][6];
struct Strip:Circ{
 struct Transform{int at[30],d[30];};
 vector<Transform> transforms;
 void prep(){
   fill();
   for(int flip=0;flip<=int(k==l);flip++)for(int s:{-1,1})for(int i=0;i<k;i++)for(int j=0;j<l;j++){
      int a[6],b[6];
      for(int v=0;v<6;v++){
         int d=s*(v<k?v-i:v-k-j);
         int u=(d+len(v))%len(v);
         b[v]=(d-u)/len(v);
         a[v]=u+(((v<k)^flip)?0:k);
      }
      Transform r{};
      for(int t=0;t<ep.size();t++){
         auto e=ep[t];int u=a[e.a],v=a[e.b];
         r.at[t]=pairs[u][v];
         r.d[t]=(s*e.x+b[e.b]-b[e.a])*(u<v?1:-1);
      }
      transforms.push_back(r);
   }
 }
 Key key(M y){
    Key z;z.fill(255);
    for(auto &t:transforms){
       Key h={};
       FOR(x,y){
          int g=lo(x),i=t.at[g],d=t.d[g];
          if(h[i]){
             int v=h[i]-16;assert(abs(v-d)==1);h[i]=min(v,d)+32;
          }else{assert(abs(d)<7);h[i]=d+16;}
       }
       int base=1000;
       for(int i=0;i<k;i++)for(int j=k;j<6;j++){
          int l=pairs[i][j];if(!h[l])continue;
          int first=int(h[l])-(h[l]>24?32:16);
          if(base==1000)base=first;
          assert(abs(first-base)<7);
          h[l]-=base;
       }
       assert(base!=1000);z=min(z,h);
    }
    return z;
 }
};
int main(){
 int n=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)pairs[i][j]=pairs[j][i]=n++;
 int id=0;long long cnt[4][32]={};
 set<Key> keys[4];
 while(true){
   Strip c;if(!c.parse())break;c.prep();
   c.subsets([&](M y,M qs){
       cnt[c.k][pc(y)]++;
       keys[c.k].insert(c.key(y|c.rim));
   });
   cerr<<++id<<" "<<c.k<<" "<<keys[c.k].size()<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
 for(int k:{2,3}){
    for(auto z:cnt[k])cerr<<z<<" ";cerr<<endl;
    for(auto h:keys[k]){
       cout<<k;for(auto v:h)cout<<" "<<int(v);cout<<"\n";
    }
 }
}

