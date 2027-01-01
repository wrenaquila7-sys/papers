#define main wide_main
#include "wide.cpp"
#undef main
using Cases=map<Face,int>;
int nv,which;
long long kinds[13][7],cnt[13][7][12],loss[13][7][12],failures=0;
set<Cases> unique_cases;
vector<Face> outer;
void enumerate(Face &a,int used){
  auto [i,d]=a.back();
  if(a.size()>=2&&edges.count(edge(i,a[0].a,1-d)))outer.push_back(a);
  if((int)a.size()>=nv-2)return;
  for(auto [x,y,u]:edges)if(x==i||y==i){
     int j=x+y-i;if((used>>j&1)||j<a[0].a)continue;
     a.push_back({j,d+(x==i?u:-u)});
     enumerate(a,used|(1<<j));a.pop_back();
  }
}
void printset(const Face &f){
 cout<<" /";
 for(auto [i,d]:f)cout<<" "<<i<<"("<<d<<")";
}
#include "stripfans.h"
long long cut[8];
bool sequence(const Face&a,const Face&b,set<Edge>&wall,Fit &base){
   int side[6]={},index[6]={};
   for(int s:{1,-1}){
      auto&f=s==1?a:b;
      int i=0;
      for(auto [x,d]:f)side[x]=s,index[x]=i++-d*int(f.size());
   }
   auto order=[&](Vertex x){
      int s=side[x.a],m=(s==1?a:b).size();
      return pair<int,int>{s,s*(index[x.a]+m*x.d)};
   };
   for(auto [i,j,d]:edges)if(side[i]&&side[i]==side[j]){
       int l=abs(order({i,0}).second-order({j,d}).second);
       if(l>=(side[i]==1?a:b).size()){cut[0]++;return true;}
   }
   if(wall.size()!=nv){
      assert(which==5&&nv==6&&wall.size()==5&&edges.size()==18);
      StripFans t(nv,wall,base);bool b0=t.run();
      fan[0]+=t.tried;fan[1]+=t.kept;fan[2]+=t.failed;
      return b0;
   }
   map<Edge,int> changed;
   for(auto &[f,m]:cells){
      Face g=f;
      sort(g.begin(),g.end(),[&](Vertex x,Vertex y){return order(x)<order(y);});
      changed[line(g[0],g[2])]+=m;
      changed[line(g[1],g[3])]+=m;
   }
   StripFans t(nv,wall,base);
   for(auto e:edges){
      int x=changed[e];
      if(wall.count(e)?x!=0:(x!=2&&x!=4)){cut[1]++;return true;}
      if(x==4)t.twice.insert(e);
   }
   bool b0=t.run();fan[0]+=t.tried;fan[1]+=t.kept;fan[2]+=t.failed;
   return b0;
}
bool test(Face a,Face b){
  int B=a.size()+b.size(); 
  cnt[which][nv][B]++;
  int angle=2*nv-B-(nv-B>=2?1:0);
  Fit p(nv,angle);
  set<Edge> wall;
  for(int s:{1,-1}){
     auto f=s==1?a:b;
     int start=f[0].a;
     p.wedge(start,nv,s);
     f.push_back({start,1});
     for(int j=1;j<f.size();j++){
        auto x=f[j-1],y=f[j];
        p.wedge(x.a,y.a,s);p.wedge(nv,y.a,x.d*s);p.wedge(x.a,nv,y.d*s);
        wall.insert(line(x,y));
     }
  }
  Fit base=p;
  for(Edge e:edges)p.basic(e,wall.count(e));
  for(auto &f:tri)p.triple(line(f[0],f[1]),line(f[1],f[2]),line(f[0],f[2]));
  for(auto &[f,m]:cells){
     Cost v{16,m>=2?768:0,{}};
     for(int i=0;i<4;i++)for(int j=0;j<i;j++)v.w.push_back({line(f[i],f[j]),1});
     p.opt.push_back(v);
  }
  if(p.solve())return true;
  if(sequence(a,b,wall,base))return true;
  failures++;loss[which][nv][B]++;
  if(failures<=200){
    cout<<"miss "<<which<<" "<<nv<<" "<<B<<" "<<cells.size()<<" "<<edges.size();
    printset(a);printset(b);cout<<" ::";
    for(auto [f,m]:cells)printset(f),cout<<"*"<<m;
    cout<<endl;
  }
  return false;
}
Cases canon(const Cases&c,int n){
 vector<int>w(n);
 iota(w.begin(),w.end(),0);
 Cases best;
 do for(int s:{1,-1}){
   map<pair<int,int>,int> links;
   for(auto &[f,r]:c)for(auto x:f)for(auto y:f)if(x.a!=y.a){
      pair<int,int> e{w[x.a],w[y.a]};int v=s*(y.d-x.d);
      auto it=links.find(e);
      if(it==links.end()||it->second>v)links[e]=v;
   }
   int used=1;vector<int> shift(n);
   for(int i=1;i<n;i++){
      bool found=false;
      for(auto [e,v]:links){
         auto [a,b]=e;
         if((used>>a&1)&&!(used>>b&1)){shift[b]=shift[a]+v;used|=1<<b;found=true;break;}
      }
      assert(found);
   }
   Cases t;
   for(auto &[f,r]:c){
       Face g;for(auto [a,d]:f)g.push_back({w[a],s*d-shift[w[a]]});
       t[norm(g)]=r;
   }
   if(best.empty()||t<best)best=t;
 }while(next_permutation(w.begin(),w.end()));
 return best;
}
bool legal(const Cases&c){
 map<pair<int,int>,int> fst;
 for(auto &[f,m]:c){
    if(popcount(unsigned(letters(f)))!=4)return false;
    for(auto x:f)for(auto y:f)if(x.a<y.a){
       pair<int,int> key{x.a,y.a};int v=y.d-x.d;
       if(fst.count(key)){
           if(abs(fst[key]-v)>1)return false;
           fst[key]=min(fst[key],v);
       }else fst[key]=v;
    }
 }
 for(auto &[f,m]:c)for(auto x:f)for(auto y:f)
    if(x.a<y.a&&y.d-x.d-fst[{x.a,y.a}]>1)return false;
 return true;
}
void evaluate(Cases c,int n){
 if(!legal(c))return;
 c=canon(c,n);
 if(!unique_cases.insert(c).second)return;
 nv=n;
 cells.clear();edges.clear();tri.clear();outer.clear();
 int sum=0;
 for(auto &[f,m]:c){add(f,m);sum+=m;}
 assert(sum==12);
 kinds[which][nv]++;
 for(int i=0;i<nv;i++){Face a{{i,0}};enumerate(a,1<<i);}
 for(auto &a:outer)for(auto &b:outer)
    if(a<b&&!(letters(a)&letters(b)))test(a,b);
}
void attach(Cases c,int n){
 if(!legal(c))return;
 if(c.size()==6){evaluate(c,n);return;}
 if(c.size()==5)for(auto &[f,m]:c){m+=2;evaluate(c,n);m-=2;}
 set<Face> faces;
 for(auto &[f,r]:c){
   for(int j=0;j<4;j++){
      Face g=f;g.erase(g.begin()+j);
      faces.insert(norm(g));
   }
 }
 for(auto g:faces)for(int x=n==4?n:0;x<=n;x++)if(!(letters(g)>>x&1)){
    for(int d=(x==n?0:-8);d<=(x==n?0:8);d++){
       g.push_back({x,d});
       Face h=norm(g);g.pop_back();
       if(c.count(h))continue;
       c[h]=2;attach(c,n+(x==n));c.erase(h);
    }
 }
}
void window(int k,int t){
  int z[6]={},exitmask=0,sum=0;
  for(int i=0;i<k;i++){
     z[i]=2+t%(k-1);t/=k-1;
     sum+=z[i];exitmask|=1<<((i+z[i])%k);
  }
  if(sum!=4*k||exitmask+1!=(1<<k))return;
  for(int i=1;i<k;i++){
     for(int j=0;j<k;j++)if(z[j]!=z[(j+i)%k]){
         if(z[j]>z[(j+i)%k])return;break;
     }
  }
  auto build=[&](int a,int b,int h){
      Cases c;
      for(int i=0;i<k;i++){
         Face f;
         for(int j=0;j<k;j++){
             int d=j>i?-1:0;
             if(i<j+d*k+z[j]){
               if(j==b)f.push_back({a,d+h});
               else f.push_back({j-(b>=0&&j>b),d});
             }
         }
         assert(f.size()==4);
         if(popcount(unsigned(letters(f)))!=4)return;
         c[norm(f)]=2;
      }
      if((int)c.size()!=k)return;
      attach(c,k-(b>=0));
  };
  build(-1,-1,0);
  if(k==6)for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int d=-6;d<=6;d++)build(i,j,d);
}
void odd(){
 which=8;
 Cases c;
 for(int d:{0,1})for(int i=0;i<4;i++){
    Face f{{4,d}};for(int j=0;j<4;j++)if(j!=i)f.push_back({j,0});
    c[norm(f)]++;
 }
 for(int j:{1,2}){
    Cases t=c;
    t[norm({{4,0},{0,0},{1,0},{3,-1}})]+=2;
    t[norm({{4,1},{3,0},{j,0},{0,1}})]+=2;
    evaluate(t,5);
 }
 which=10;
 c.clear();
 for(int d:{0,1})for(int i=0;i<5;i++){
    Face f;for(int j=0;j<5;j++)if(j!=i)f.push_back({j,j<3?0:d});
    c[norm(f)]++;
 }
 c[norm({{3,0},{4,0},{0,0},{1,-1}})]+=2;
 evaluate(c,5);
}
int main(){
 for(int k:{4,5,6}){
   which=k;int lim=1;for(int i=0;i<k;i++)lim*=k-1;
   for(int x=0;x<lim;x++)window(k,x);
   cerr<<"cycles "<<k<<" "<<unique_cases.size()<<" "<<failures<<endl;
 }
 odd();
 for(int i:{4,5,6,8,10})for(int n:{5,6})if(kinds[i][n]){
   cout<<i<<" "<<n<<" "<<kinds[i][n]<<" ";
   for(int b=4;b<=n;b++)cout<<" "<<cnt[i][n][b]<<"("<<loss[i][n][b]<<")";
   cout<<endl;
 }
 cout<<"cuts "<<cut[0]<<" "<<cut[1]<<" fans "<<fan[0]<<" "<<fan[1]<<" "<<fan[2]<<" worst "<<most<<" elapsed "<<double(clock())/CLOCKS_PER_SEC<<endl;
 assert(!failures);
}
