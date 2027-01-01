#include "../six/match.cpp"
#include "enhanced.h"
Shape V0,W0;
struct Tri{
 int i,j,k;
};
vector<Tri> faces;
void cases(int h){
 if(h==14){
    V0={0,X,Z-Y,Z};W0={-Y,0,Z-Y};
    faces={{0,0,1},{0,2,2},{2,0,0},{2,3,2},{3,2,0},{3,3,1}};
 }else{
    V0={0,Z-Y,Z-X,Z};W0={-Y,-X,0};
    faces={{0,0,2},{1,0,1},{2,0,0},{3,1,0},{3,2,1},{3,3,2}};
 }
 for(auto [i,j,k]:faces)assert(V0[j]==U[i]+W0[k]);
}
Graph base(){
 Graph g;g.add(0,1,U);g.add(0,2,V0);g.add(1,2,W0);
 for(auto [i,j,k]:faces)g.face(i,4+j,8+k);
 return g;
}
struct Apex{
 vector<pair<int,int>> w;
 Shape x,y,z;
 bool put(int f,int a){
    auto [i,j,k]=faces[f];int b=a-U[i],c=a-V0[j];
    if(!add(x,a)||!add(y,b)||!add(z,c))return false;
    w.emplace_back(f,a);
    return true;
 }
 bool add(Shape&t,int p){
    if(t.contains(p))return true;
    if(t.n>=4||!addable(t,p))return false;
    t[t.n++]=p;return true;
 }
 void apply(Graph &g,int q)const{
    int t=g.m;
    g.add(0,q,x);g.add(1,q,y);g.add(2,q,z);
    auto label=[](const Shape&r,int s){int l=find(r.begin(),r.end(),s)-r.begin();assert(l<r.n);return l;};
    for(auto [f,a]:w){
      auto [i,j,k]=faces[f];
      g.tet(i,4+j,t+label(x,a),8+k,t+x.n+label(y,a-U[i]),t+x.n+y.n+label(z,a-V0[j]));
    }
 }
};
vector<Apex> sets1;
long long stats[14][4];
vector<int> D;
void run(Apex a){
 int start=0;
 if(!a.w.empty())start=a.w.back().first;
 for(int f=start;f<6;f++)for(int x:D){
    if(!a.w.size()&&x)continue;
    if(!a.w.empty()&&f==start&&(x<=a.w.back().second))continue;
    if(a.w.size()>=2&&a.w[a.w.size()-2].first==f)continue;
    Apex b=a; if(!b.put(f,x))continue;
    int h=b.w.size();stats[h][0]++;
    auto g=base();b.apply(g,3);
    if(g.bad(50))continue;stats[h][1]++;if(h>=2&&Extended(g).extra(240))continue;stats[h][2]++;
    sets1.push_back(b);
    run(b);
 }
}
#include "combo.h"
#include "end.h"
int main(int argc,char**argv){
 anchor=big=4;gen();assert(argc==2&&(atoi(argv[1])==14||atoi(argv[1])==15));cases(atoi(argv[1]));
 for(int i=-MD;i<=MD;i++)if(!i||ok(i))D.push_back(i);
 run(Apex{});
 for(int i=1;i<=12;i++)if(stats[i][0])cout<<"size "<<i<<" "<<stats[i][0]<<" "<<stats[i][1]<<" "<<stats[i][2]<<endl;
 cout<<"size "<<sets1.size()<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
 for(auto &a:sets1)assert(a.w.size()<=6);
 combine();
 process(atoi(argv[1]));
}
