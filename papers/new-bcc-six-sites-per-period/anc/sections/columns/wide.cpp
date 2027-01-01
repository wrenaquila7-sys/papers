#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions necessary
#endif
#include "fit.h"
struct Vertex{
   int a,d;
   bool operator<(Vertex y)const{return tie(a,d)<tie(y.a,y.d);}
};
using Face=vector<Vertex>;
map<Face,int> cells;
set<Edge> edges;
set<Face> tri;
int total[64],bad[64],id;
Edge line(Vertex x,Vertex y){return edge(x.a,y.a,y.d-x.d);}
Face norm(Face f){
  sort(f.begin(),f.end());int d=f[0].d;
  for(auto&[i,k]:f)k-=d;
  return f;
}
void add(Face f,int m){
  assert(f.size()==4);
  cells[norm(f)]+=m;
  for(int i=0;i<4;i++){
      Face t=f;t.erase(t.begin()+i);tri.insert(norm(t));
      for(int j=0;j<i;j++)edges.insert(line(f[j],f[i]));
  }
}
void setup(int k,int kind){
  cells.clear();edges.clear();tri.clear();
  auto vert=[k](int x){return Vertex{x%k,x/k};};
  for(int j=0;j<k;j++){
     Face u;
     for(int i=0;i<4;i++)u.push_back(vert(j+i));
     add(u,kind==0&&(j==0||(k==5&&j==1))?1:2);
  }
  if(kind==0){
     Face u;
     for(int i=0;i<k;i++)u.push_back(vert(i));
     if(k==4)u.push_back(Vertex{4,0});
     for(int r=0;r<5;r++){
        if(r==4||(k==5&&r==0))continue;
        Face t;assert(u.size()==5);for(int i=0;i<5;i++)if(i!=r)t.push_back(u[i]);add(t,1);
     }
  }else if(k==4){
     Face u{{4,0}};for(int j=0;j<4;j++)if(j!=kind-1)u.push_back(vert(j));add(u,2);
  }
  int sum=0;for(auto &[f,m]:cells)sum+=m;
  assert(sum==(kind?10:11));
  assert(edges.size()==sum+5);
}
vector<Face> paths;
void extend(Face &a,int used){
  auto [i,d]=a.back();
  if(a.size()>=2&&edges.count(edge(i,a[0].a,1-d)))paths.push_back(a);
  if(a.size()==3)return;
  for(auto [x,y,u]:edges)if(x==i||y==i){
     int j=x+y-i;if((used>>j&1)||j<a[0].a)continue;
     a.push_back({j,d+(x==i?u:-u)});
     extend(a,used|(1<<j));a.pop_back();
  }
}
int letters(const Face&f){int t=0;for(auto [i,u]:f)t|=1<<i;return t;}
#include "fans.h"
long long fan[3];
void check(Face a,Face b){
  total[id]++;
  Fit p(5,10-a.size()-b.size());
  set<Edge> wall;
  for(int s:{1,-1}){
     auto f=s==1?a:b;
     int start=f[0].a;
     p.wedge(start,5,s);
     f.push_back({start,1});
     for(int j=1;j<f.size();j++){
        auto x=f[j-1],y=f[j];
        p.wedge(x.a,y.a,s);p.wedge(5,y.a,x.d*s);p.wedge(x.a,5,y.d*s);
        wall.insert(line(x,y));
     }
  }
  Fit base=p;
  for(Edge e:edges)p.basic(e,wall.count(e));
  for(auto &f:tri)p.triple(line(f[0],f[1]),line(f[1],f[2]),line(f[0],f[2]));
  for(auto &[f,m]:cells){
     Cost v{16,m==2?768:0,{}};
     for(int i=0;i<4;i++)for(int j=0;j<i;j++)v.w.push_back({line(f[i],f[j]),1});
     p.opt.push_back(v);
  }
  if(p.solve())return;
  if(wall.size()==5){
     Fans t(5,wall,base);
     bool b=t.run();fan[0]+=t.tried;fan[1]+=t.kept;fan[2]+=t.failed;
     if(b)return;
  }
  bad[id]++;
  cout<<"bad "<<id;
  for(auto f:{a,b}){
     cout<<" /";
     for(auto [i,d]:f)cout<<" "<<i<<"("<<d<<")";
  }
  cout<<endl;
}
void series(int bits,bool K){
    int z[5];bool take[5]={};int sum=0;
    for(int i=0;i<5;i++){
       z[i]=2+((bits>>(2*i))&3);
       int j=(i+z[i])%5;
       if(take[j])return;
       take[j]=true;sum+=z[i];
    }
    if(sum!=20||(K&&z[0]==5))return;
    cells.clear();edges.clear();tri.clear();
    Face a,b;
    for(int i=-1;i<4;i++){
       Face f;
       for(int j=0;j<5;j++){
          int d=j>i?-1:0;
          if(i<j+5*d+z[j])f.push_back({j,d});
       }
       assert(f.size()==4);
       if(i==-1)a=f;if(i==0)b=f;
       if(i>0||!K)add(f,2);
    }
    if(K){
       a.push_back({0,0});
       for(int i=0;i<5;i++){
          Face f;assert(a.size()==5);for(int j=0;j<5;j++)if(i!=j)f.push_back(a[j]);add(f,1);
       }
    }
    assert(edges.size()==15+K);
    paths.clear();id++;
    for(int i=0;i<5;i++){Face a{{i,0}};extend(a,1<<i);}
    for(auto &a:paths)for(auto &b:paths)
       if(a<b&&!(letters(a)&letters(b)))check(a,b);
    cout<<"sum "<<id<<" "<<paths.size()<<" "<<total[id]<<" "<<bad[id]<<" "<<most<<" fans "<<fan[0]<<" "<<fan[1]<<" "<<fan[2];
    cout<<" shape ";for(auto h:z)cout<<h;cout<<" "<<K<<endl;
}
int main(){
 for(int k:{4})for(int h=0;h<=(k==4?4:1);h++){
    setup(k,h);paths.clear();id++;
    for(int i=0;i<5;i++){Face a{{i,0}};extend(a,1<<i);}
    for(auto &a:paths)for(auto &b:paths)
       if(a<b&&!(letters(a)&letters(b)))check(a,b);
    cout<<"sum "<<id<<" "<<paths.size()<<" "<<total[id]<<" "<<bad[id]<<" "<<most<<" fans "<<fan[0]<<" "<<fan[1]<<" "<<fan[2]<<endl;assert(!bad[id]);
 }
 for(int x=0;x<1024;x++){series(x,false);series(x,true);}
 for(int x=1;x<=id;x++)assert(bad[x]==0);
 return 0;
}
