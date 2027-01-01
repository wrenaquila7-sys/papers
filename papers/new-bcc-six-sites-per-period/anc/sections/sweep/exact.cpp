#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions are needed
#endif
using U=uint64_t;
constexpr int N=7;
int n;
int e(int i,int j){return min(i,j)*N+max(i,j);}
U bit(int i,int j){return U(1)<<e(i,j);}
struct State{
  struct Flip{int i,j,mask;U next;};
  U key[7];vector<Flip> flip;
  vector<int> face;
};
map<U,State> states;
U rim=0;
void expand(U m){
 if(states.count(m))return;
 auto &s=states[m];
 for(int a=0;a<n;a++){
    s.key[a]=~U(0);
    for(int p:{-1,1}){
       U h=0;
       for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(m&bit(i,j))
           h|=bit((n+p*(i-a))%n,(n+p*(j-a))%n);
       s.key[a]=min(s.key[a],h);
    }
 }
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(bit(i,j)&m){
    int k=0,z=0;
    for(int l=0;l<n;l++)if(l!=i&&l!=j&&(bit(i,l)&m)&&(bit(j,l)&m)){
        k+=1<<l;z++;
        if(j<l)s.face.push_back((1<<i)+(1<<j)+(1<<l));
    }
    if(bit(i,j)&rim){assert(z==1);continue;}
    assert(z==2);
    int a=countr_zero(unsigned(k)),b=countr_zero(unsigned(k&(k-1)));
    U x=m^bit(i,j)^bit(a,b);
    s.flip.push_back({e(i,j),e(a,b),k+(1<<i)+(1<<j),x});
    expand(x);
 }
 assert(s.face.size()==n-2&&s.flip.size()==n-3);
}
struct Tet{
   int v[4],w[4];
   Tet(int m,int u,int a=-1){
      int h=0;
      for(int i=0;i<n;i++)if(m>>i&1){
         v[h]=i;w[h++]=u>>i&1;
         if(i==a){v[h]=i;w[h++]=1;assert(!(u>>i&1));}
      }
      assert(h==4);
   }
};
vector<Tet> tower;
vector<pair<int,int>> event;
long long cnt[64],bad[64],eq[64],nodes[64];
double worst=2;
#include "compare.h"
int enters[N*N],seams[N*N],last[N*N],beg[N*N];
U start;
void finish(){
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
       int h=e(i,j);U r=bit(i,j);if(r&rim)continue;
       if(r&start){if(!enters[h])return;}
       else if(enters[h]&&!(beg[h]|(~last[h]&((1<<i)|(1<<j)))))return;
    }
    cnt[tower.size()]++;
    estimate();
}
void grow(U state,int used){
    nodes[event.size()]++;
    if(state==start&&used==(1<<n)-1){finish();return;}
    auto &s=states.at(state);
    for(int a=0;a<n;a++)if(!(used>>a&1)&&(used||!a)&&s.key[a]>=start){
       int h=tower.size();bool ok=true;
       for(int b=0;b<n;b++)if(b!=a&&bit(a,b)&state&&!(bit(a,b)&rim)){
          int p=e(a,b);
          if(++seams[p]+max(1,enters[p])>2)ok=false;
       }
       if(ok){
          for(int f:s.face)if(f>>a&1)tower.emplace_back(f,used,a);
          event.emplace_back(a,-1);
          grow(state,used+(1<<a));
          event.pop_back();
          while(tower.size()>h)tower.pop_back();
       }
       for(int b=0;b<n;b++)if(b!=a&&bit(a,b)&state&&!(bit(a,b)&rim))--seams[e(a,b)];
    }
    if(!used)return;
    for(auto [x,y,m,t]:s.flip){
       auto endpoints=[](int p){return (1<<(p/N))|(1<<(p%N));};
       int f=used&endpoints(y);
       if(seams[y]+enters[y]>=2)continue;
       if(last[y]==f)continue;
       int z=last[x];last[x]=used&endpoints(x);
       if(!enters[y])beg[y]=f;
       enters[y]++;
       event.emplace_back(x,y);
       tower.emplace_back(m,used);
       grow(t,used);
       tower.pop_back();
       event.pop_back();
       enters[y]--;last[x]=z;
    }
}
long long sum(long long*a){return accumulate(a,a+64,0LL);}
int main(int argc,char**argv){
 n=atoi(argv[1]);assert(n>=3&&n<=6);
 U s=0;
 for(int i=0;i<n;i++){rim|=bit(i,(i+1)%n);if(i)s|=bit(0,i);}
 expand(s|rim);
 fill(last,last+N*N,-1);
 for(auto &[m,u]:states){
    start=m;
    grow(m,0);
    cerr<<m<<" "<<sum(nodes)<<" "<<sum(cnt)<<" "<<sum(bad)<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 for(int i=0;i<64;i++)if(cnt[i])cout<<n<<" T="<<i<<" "<<cnt[i]<<" equal "<<eq[i]<<" bad "<<bad[i]<<endl;
 cout<<n<<" total "<<sum(cnt)<<" equal "<<sum(eq)<<" bad "<<sum(bad)<<" PASS"<<endl;
}
