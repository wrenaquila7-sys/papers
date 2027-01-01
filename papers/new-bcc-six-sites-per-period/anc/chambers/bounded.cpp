#define main wide_main
#include "../sections/columns/wide.cpp"
#undef main
using U=uint32_t;
using Q=uint64_t;
int low(auto x){return countr_zero(x);}
#include "../sections/sixband/fan.h"
struct Core{
 int n=6;
 Face list[60];
 Edge labels[30];
 U pairmask[60]={};
 Q all=(Q(1)<<60)-1,hit[30]={},adj[60]={},skip[3][1024]={};
 int dist[60][60]={};
 int rep=0;
 int shift[6]={};
 U wall;
 map<Edge,int> index;
 int bit(Edge e){
   if(!index.count(e)){
      int i=index.size();assert(i<30);
      index[e]=i;labels[i]=e;
   }
   return index[e];
 }
 void init(const set<Edge>&outer){
    for(Edge e:outer)bit(e);
    wall=(1U<<index.size())-1;
    int count=0;
    for(int x=0;x<n;x++)for(int y=0;y<x;y++)for(int r=0;r<4;r++){
        Face f;
        for(int j=0;j<n;j++)if(j!=x&&j!=y)f.push_back({j,0});
        for(int i=0;i<r;i++)f[i].d=1;
        f=norm(f);list[count]=f;
        for(auto i:f)for(auto j:f)if(i.a<j.a){
           int k=bit(line(i,j));pairmask[count]|=1U<<k;
           hit[k]|=Q(1)<<count;
        }
        count++;
    }
    assert(count==60&&index.size()==30);
    for(int i=0;i<60;i++)for(int j=0;j<i;j++)if(popcount(pairmask[i]&pairmask[j])>=3){
       for(int d=-2;d<=2;d++){
          int eq=0;for(auto x:list[i])for(auto y:list[j])eq+=(x.a==y.a&&x.d==y.d+d);
          if(eq>=3){
              assert(eq==3&&!(adj[i]>>j&1));
              adj[i]|=Q(1)<<j;adj[j]|=Q(1)<<i;dist[i][j]=d;dist[j][i]=-d;
          }
       }
    }
    for(int i=0;i<3;i++)for(U m=1;m<1024;m++)skip[i][m]=skip[i][m&(m-1)]|hit[i*10+low(m)];
 }
 Q eligible(U e){
     U z=~e&((1U<<30)-1);
     return all&~(skip[0][z&1023]|skip[1][(z>>10)&1023]|skip[2][z>>20]);
 }
 long long tried[31]={},left[31]={};
 bool test(U m,Fit &p){
    Fit a=p;
    for(U t=m;t;t&=t-1){int i=low(t);a.basic(labels[i],wall>>i&1);}
    return a.solve();
 }
#include "boundvalid.h"
 void calc(Face a,Face b){
    int q=2*n-a.size()-b.size();
    Fit p(n,q);set<Edge> outer;
    for(int s:{1,-1}){
        auto f=s==1?a:b;
        int start=f[0].a;
        p.wedge(start,n,s);
        f.push_back({start,1});
        for(int j=1;j<f.size();j++){
           auto x=f[j-1],y=f[j];
           p.wedge(x.a,y.a,s);p.wedge(n,y.a,x.d*s);p.wedge(x.a,n,y.d*s);
           outer.insert(line(x,y));
        }
    }
    init(outer);make();
    for(auto &[i,r]:a)interior&=~(1<<i);
    for(auto &[i,r]:b)interior&=~(1<<i);
    U ban=0;
    for(auto &f:{a,b}){
       int r=0;int v[6]={},mask=0,k=f.size();
       for(auto [i,t]:f){v[i]=r++-k*t;mask|=1<<i;}
       for(int j=0;j<30;j++){
          auto [x,y,d]=labels[j];
          if((mask>>x&mask>>y&1)&&abs(v[y]+d*k-v[x])>k)ban|=1U<<j;
       }
    }
    assert(!(ban&wall));
    U available=((1U<<30)-1)&~(ban|wall);
    Q pool=eligible(wall|available);
    U use=0;
    for(Q g=pool;g;g&=g-1)use|=pairmask[low(g)];
    // A rim edge can be supported only by the persistent triangle.
    available&=use;
    int h=popcount(available);
    vector<bool> sure(1<<h);
    U A=0;
    int checked=0,un=0;
    for(U e=0;e<(1U<<h);e++,A=(A-available)&available){
       for(U t=e;t;t&=t-1)if(sure[e^(t&-t)]){sure[e]=1;break;}
       if(sure[e])continue;
       U current=wall|A;
       Q can=eligible(current);
       if(popcount(can)<5)continue;
       U c=0;for(Q t=can;t;t&=t-1)c|=pairmask[low(t)];if(((current^c)&~wall)||popcount(current^c)>1+(popcount(wall)==5))continue;
       if(!valid(current,can))continue;
       checked++;
       if(test(current,p)){sure[e]=1;continue;}
       un++;
       if(!final(current,can,p)){
           cout<<"left "<<id<<" "<<current<<" "<<can<<endl;
           if(screening[5]>10)return;
       }
    }
    cout<<id<<" "<<h<<" "<<checked<<" "<<un<<" ";
    for(int i=2;i<10;i++)cout<<screening[i]<<" ";cout<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
};
int main(int argc,char**argv){
  int k;long long fail=0;
  while(cin>>k){
     auto read=[](int k){
         Face f;
         for(int i=0;i<k;i++){
            int z;cin>>z;int a=(z+60)%6;
            f.push_back({a,(z-a)/6});
         }
         return f;
     };
     Face a=read(k);cin>>k;Face b=read(k);
     id++;
     if(argc>1&&id<atoi(argv[1]))continue;
     if(argc>2&&id>atoi(argv[2]))break;
     Core p;p.calc(a,b);
     fail+=p.screening[5];
  }
  cout<<"failed "<<fail<<endl;
  assert(!fail);
}
