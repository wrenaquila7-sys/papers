#define main wide_main
#include "../columns/wide.cpp"
#undef main
using U=uint32_t;
using Q=uint64_t;
int low(auto x){return countr_zero(x);}
#include "fan.h"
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
#include "valid2.h"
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
    int k=outer.size(),h=30-k;
    vector<bool> sure(1<<h);
    int undo=0;long long t0=0;
    for(U e=0;e<(1U<<h);e++){
       for(U t=e;t;t&=t-1)if(sure[e^(t&-t)]){sure[e]=1;break;}
       if(sure[e])continue;
       U A=wall|(e<<k);
       Q can=eligible(A);
       if(!valid(A,can))continue;
       int size=popcount(A);
       tried[size]++;
       if(test(A,p))sure[e]=1;
       else{
           left[size]++;undo++;
           if(!final(A,can,p)&&screening[5]<=30)cout<<"left "<<A<<" "<<can<<" "<<popcount(A)<<" "<<popcount(can)<<endl;
       }
       if(++t0%20000==0)cerr<<e<<" "<<t0<<" "<<undo<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
    }
    assert(!screening[5]);
    cout<<"refine ";for(auto v:screening)cout<<v<<" ";cout<<endl;
    cout<<"sets "<<t0<<" "<<undo<<" time "<<clock()*1./CLOCKS_PER_SEC<<endl;
    for(int i=0;i<=30;i++)if(tried[i])cout<<i<<" "<<tried[i]<<" "<<left[i]<<endl;
 }
};
int main(int argc,char**argv){
  int i=atoi(argv[1]),j=atoi(argv[2]),k=atoi(argv[3]);
  Core p;p.calc({{0,0},{i,0}},{{j,0},{k,0}});
}
