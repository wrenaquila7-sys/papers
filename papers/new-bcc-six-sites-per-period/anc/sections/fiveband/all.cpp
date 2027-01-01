#define main supplement
#include "../columns/wide.cpp"
#undef main
using U=unsigned;
int low(U x){return countr_zero(x);}
void printset(const Face &f){cout<<" /";for(auto [i,d]:f)cout<<" "<<i<<"("<<d<<")";}
#include "../columns/stripfans.h"
struct Band{
   static const int n=5,L=20;
   Face Q[L];int z=0;
   map<Edge,int> enc;
   Edge labels[L];
   U span[L]={},nei[L]={},emask[L]={};
   int step[L][L]={};
   bool good[1<<L];
   static constexpr int LIT=3;
   int bit(Edge e){if(!enc.count(e)){int y=enc.size();assert(y<L);enc[e]=y;labels[y]=e;}return enc[e];}
   void init(){
      for(int k=0;k<5;k++)for(int l=0;l<4;l++){
         Face f;for(int j=0;j<5;j++)if(j!=k)f.push_back({j,0});
         for(int i=0;i<l;i++)f[i].d=1;
         f=norm(f);Q[z]=f;
         for(auto [x,d]:f)span[z]|=1<<x;
         for(auto x:f)for(auto y:f)if(x.a<y.a)emask[z]|=1<<bit(line(x,y));
         z++;
      }
      assert(z==20&&enc.size()==20);
      for(int i=0;i<20;i++)for(int j=0;j<i;j++){
         if(popcount(emask[i]&emask[j])<3)continue;
         for(int d=-2;d<=2;d++){
            int match=0;
            for(auto x:Q[i])for(auto y:Q[j])match+=x.a==y.a&&x.d-y.d==d;
            if(match>=3){
               assert(match==3&&!(nei[i]>>j&1));
               nei[i]|=1<<j;nei[j]|=1<<i;step[i][j]=d;step[j][i]=-d;
            }
         }
      }
   }
   bool wraps(U m){
      U queue=m&-m,seen=queue;int level[L]={};bool yes=false;
      while(queue){
         int i=low(queue);queue&=queue-1;
         for(U s=nei[i]&m;s;s&=s-1){
            int j=low(s);
            if(!(seen>>j&1)){
               seen|=1<<j;queue|=1<<j;level[j]=level[i]+step[i][j];
            }else if(level[j]!=level[i]+step[i][j])yes=true;
         }
      }
      return seen==m&&yes;
   }
#include "select.h"
   void check(Face a,Face b){
     int q=2*n-a.size()-b.size();
     Fit p(n,q);set<Edge> wall;
     for(int s:{1,-1}){
        auto f=s==1?a:b;
        int start=f[0].a;
        p.wedge(start,n,s);
        f.push_back({start,1});
        for(int j=1;j<f.size();j++){
           auto x=f[j-1],y=f[j];
           p.wedge(x.a,y.a,s);p.wedge(n,y.a,x.d*s);p.wedge(x.a,n,y.d*s);
           wall.insert(line(x,y));
        }
     }
     U must=0;
     for(auto e:wall)must|=1<<bit(e);
     memset(good,0,sizeof good);
     int passed=0;long long left=0;
     int per[21]={};
     for(U m=1;m<(1<<L);m++){
        for(U h=m;h;h&=h-1)if(good[m^(h&-h)]){good[m]=true;break;}
        if(good[m])continue;
        U used=0,v=0;
        for(U h=m;h;h&=h-1){
           int i=low(h);used|=emask[i];v|=span[i];
        }
        if((used&must)!=must||v!=31||!wraps(m))continue;
        cells.clear();tri.clear();edges.clear();
        for(U h=m;h;h&=h-1)add(Q[low(h)],1);
        Fit f=p;
        for(Edge e:edges)f.basic(e,wall.count(e));
        for(auto &t:tri)f.triple(line(t[0],t[1]),line(t[1],t[2]),line(t[0],t[2]));
        for(auto &[g,r]:cells){
          Cost w{16,0,{}};
          for(int i=0;i<4;i++)for(int j=0;j<i;j++)w.w.push_back({line(g[i],g[j]),1});
          f.opt.push_back(w);
        }
        if(f.solve())good[m]=true,passed++;
        else {
           refine(m,must,p,wall,a,b);
           per[popcount(used)]++;left++;
           if(false)cout<<"miss "<<must<<" "<<m<<" "<<used<<" "<<popcount(m)<<" "<<popcount(used)<<endl;
        }
     }
     cout<<"paths "<<must<<" "<<passed<<" "<<left;
     for(int i=0;i<=20;i++)if(per[i])cout<<" "<<i<<"="<<per[i];
     cout<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
   }
};
Band program;
int main(){
  program.init();
  program.check({{0,0},{1,0}},{{2,0},{3,0}});
  program.check({{0,0},{2,0}},{{1,0},{3,0}});
  program.check({{0,0},{3,0}},{{1,0},{2,0}});

 for(int v:{1,2}){
    Face a{{0,0},{v,0}};vector<int> b;
    for(int i=1;i<5;i++)if(i!=v)b.push_back(i);
    program.check(a,{{b[0],0},{b[1],0},{b[2],0}});
    for(int d:{0,1})program.check(a,{{b[0],0},{b[2],0},{b[1],d}});
    program.check(a,{{b[0],0},{b[2],-1},{b[1],0}});
 }

 for(int q:{5,6}){
    cout<<"test "<<q;for(int x=0;x<6;x++)cout<<" "<<program.checks[q][x];cout<<endl;assert(!program.checks[q][5]);
 }
}
