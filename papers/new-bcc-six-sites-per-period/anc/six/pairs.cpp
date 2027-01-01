#include "sets.cpp"
using M=uint64_t;
struct Pair{
 bool ok=false;
 unsigned short z[5]={};
 Pair(){}
 Pair(const Set&A,const Set&B){
    if(!B.n||!A.n){ok=true;return;}
    Graph g;
    g.add(0,1,U);
    A.put(g,2);B.put(g,3);
    if(g.bad(20))return;
    ok=true;
    for(int u=0;u<big;u++)
    for(int i=0;i<A.each[u];i++)for(int j=0;j<B.each[u];j++){
       Graph h=g;
       int y=A.rows[u][i],t=B.rows[u][j];
       int r=find(A.w.begin(),A.w.end(),A.v[y]-U[u])-A.w.begin();
       int s=find(B.w.begin(),B.w.end(),B.v[t]-U[u])-B.w.begin();
       int p=h.m;h.add(2,3,{B.v[t]-A.v[y]});
       h.tet(u,h.offset[1]+y,h.offset[3]+t,h.offset[2]+r,h.offset[4]+s,p);
       if(!h.bad())z[u]|=1<<(4*i+j);
    }
 }
 Pair rev()const{
    Pair p;p.ok=ok;
    for(int j=0;j<big;j++)for(int i=0;i<16;i++)if(z[j]>>i&1)p.z[j]|=1<<(i%4*4+i/4);
    return p;
 }
};
vector<vector<Pair>> table;
struct Sym{
 V o,x0,y0,z0;
 V app(V v)const{return x(v)*x0+y(v)*y0+z(v)*z0;}
 Shape apply(Shape t)const{for(int&v:t)v=app(v);sort(t.begin(),t.end());return t;}
};
vector<bool> nice1;
void canon(){
 vector<Sym> syms;
 for(int o:U)for(int a:U)for(int b:U)for(int c:U){
    Sym s{o,a-o,b-o,c-o};
    if(abs(det(s.x0,s.y0,s.z0))==1&&s.apply(U)+o==U)syms.push_back(s);
 }
 for(auto &q:sets){
   bool ok=true;
   for(auto &s:syms)for(int inv=0;inv<2;inv++){
      Shape v=s.apply(inv?q.w.neg():q.v),w=s.apply(inv?q.v.neg():q.w);
      int k=v[0];v=v-k;w=w-s.o-k;
      if(v<q.v||(v==q.v&&w<q.w))ok=false;
   }
   nice1.push_back(ok);
 }
}
using I64=long long;
int N;
I64 count0[20]={},count1[20]={},stats0[20]={},stats1[20]={};
void setup(){
  canon();
  for(int i=0;i<sets.size();i++)if(nice1[i])count0[sets[i].n]++;
  cout<<"nice ";for(int i=0;i<8;i++)cout<<count0[i]<<" ";cout<<endl;
  N=sets.size();table.resize(N,vector<Pair>(N));
  for(int i=0;i<N;i++){
     for(int j=0;j<=i;j++){
        Pair p(sets[i],sets[j]);
        if(!p.ok)continue;
        table[i][j]=p;table[j][i]=p.rev();
        int n=0;
        for(int k=0;k<big;k++)n+=popcount(p.z[k]);
        count1[min(n,19)]++;
     }
     if(!(i%200))cerr<<"pairs "<<i<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
  }
  cout<<"pairs ";for(I64 t:count1)cout<<t<<" ";cout<<double(clock())/CLOCKS_PER_SEC<<endl;
}
#ifdef CYCLE
#include "cycles.h"
#endif
struct Group {
  int idx[4],tot=0;
  void run(int n){
    stats0[n]++;
    int high=n?idx[n-1]:0;
    for(int i=n?high:0;i<N;i++){
       auto &A=sets[i];int t=tot+A.n;
       if(t+(3-n)*A.n<3*big)break;
       if(!n&&!nice1[i])continue;
       bool ok=true;
       for(int j=0;j<n;j++)if(!table[idx[j]][i].ok)ok=false;
       if(!ok)continue;
       idx[n]=i;
       stats1[n]++;
       if(n<3){tot+=A.n;run(n+1);tot-=A.n;continue;}
       for(int u=0;u<big;u++){
          int all=0,mx=0;
          for(int j:idx)all+=sets[j].each[u],mx=max(mx,sets[j].each[u]);
          if(all<3||2*mx>all){ok=false;break;}
       }
       if(!ok)continue;stats1[4]++;
       for(int u=0;u<big&&ok;u++)for(int k=0;k<4&&ok;k++){
          for(int j=0;j<sets[idx[k]].each[u];j++){
             int p=0;
             for(int l=0;l<4;l++)if(l!=k)p+=popcount(unsigned(table[idx[k]][idx[l]].z[u]>>(4*j))&15);
             if(p<2){ok=false;break;}
          }
       }
       if(!ok)continue;stats1[5]++;
#ifdef CYCLE
       Cycles c(idx); c.solve();
#endif
    }
  }
};
int main(int argc,char**argv){
 assert(argc==2);anchor=big=atoi(argv[1]);assert(big==4||big==5);gen();make_sets();setup();
 Group g{};g.run(0);
 for(auto v:stats0)cout<<v<<" ";cout<<endl;
 for(auto v:stats1)cout<<v<<" ";cout<<double(clock())/CLOCKS_PER_SEC<<endl;
#ifdef FILL
 assert(stats1[8]>0);
 cout<<"total fill ";for(int i=0;i<=6;i++)cout<<fillcnt[i]<<" ";cout<<endl;
 cout<<"PASS"<<endl;
#endif
}
