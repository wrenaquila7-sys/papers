#ifdef EXTRA
#include "extra.h"
#endif
#ifdef FILL
#include "fill.h"
#endif
struct Cycles {
 const Set *q[4];int *id;
 Cycles(int *idx):id(idx){for(int i=0;i<4;i++)q[i]=&sets[idx[i]];}
 struct Cycle {
    int n;
    int site[16],k[16],v[16],w[16];
 };
 vector<Cycle> opt[5];
 int u,order[5];
 int adj[16];
 Cycle c;
 bool make_cycles(int p,int prev,int rest){
    if(!rest){
       if((adj[prev]&1)&&(c.site[p-1]*4+c.k[p-1]>c.site[1]*4+c.k[1])){
          c.n=p;
          opt[u].push_back(c);
          if(opt[u].size()>4000)throw 1;
       }
       return true;
    }
    for(int z=adj[prev]&rest;z;z&=z-1){
       int g=__builtin_ctz(z),s=g/4,k=g%4;
       c.site[p]=s;c.k[p]=k;
       auto &A=*q[s];
       c.v[p]=A.rows[u][k];c.w[p]=find(A.w.begin(),A.w.end(),A.v[c.v[p]]-U[u])-A.w.begin();
       assert(c.w[p]<A.w.n);
       make_cycles(p+1,g,rest^(1<<g));
    }
    return true;
 }
 bool generate(int h){
    u=h;order[h]=h;
    memset(adj,0,sizeof adj);int mask=0;
    for(int i=0;i<4;i++){
       for(int k=0;k<q[i]->each[h];k++){
          mask|=1<<(4*i+k);
          for(int j=0;j<4;j++)if(i!=j)adj[4*i+k]|=((table[id[i]][id[j]].z[h]>>(4*k))&15)<<(4*j);
       }
    }
    int first=__builtin_ctz(mask);
    // Start at the least vertex. Move its bit to 0 for the closing-edge test.
    assert(first%4==0);
    int i=first/4;
    auto &A=*q[i];
    c.site[0]=i;c.k[0]=0;c.v[0]=A.rows[h][0];c.w[0]=find(A.w.begin(),A.w.end(),A.v[c.v[0]]-U[h])-A.w.begin();
    if(first){
       for(int j=0;j<16;j++)if(adj[j]>>first&1)adj[j]|=1;
    }
    make_cycles(1,first,mask^(1<<first));
    return !opt[h].empty();
 }
 Shape z[4][4];
 struct Tet{int u,i,j,l,r,a,b,d;};
 Tet t[40];
 int nt=0;
 const Cycle*selected[5];
#include "planar.h"
#ifdef OUTSIDE
#include "outside.h"
#endif
 void evaluate(){
    if(!orient(0))return;
    stats1[8]++;if(!(stats1[8]%100000))cout<<"progress "<<stats1[6]<<" "<<stats1[7]<<" "<<stats1[8]<<" "<<stats1[9]<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    Graph g;
    g.add(0,1,U);
    int l[4],r[4];
    int p[4][4]={};
    for(int i=0;i<4;i++)if(q[i]->n){
       l[i]=g.m;r[i]=g.m+q[i]->v.n;
       q[i]->put(g,2+i);
    }
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(z[i][j].n){
       p[i][j]=g.m;
       g.add(i+2,j+2,z[i][j]);
    }
    for(int h=0;h<nt;h++){
       auto [u,i,j,v,w,a,b,d]=t[h];
       g.tet(u,l[i]+v,l[j]+a,r[i]+w,r[j]+b,p[i][j]+d);
       g.face(l[i]+v,l[j]+a,p[i][j]+d);
       g.face(r[i]+w,r[j]+b,p[i][j]+d);
    }
#ifdef CHECK
    if(g.bad(28))return;
#endif
    stats1[15]++;
#ifdef STRONG
    if(g.strong())return;
#endif
    stats1[16]++;
#ifdef OUTSIDE
    {Outer b;if(b.solve(*this,g))return;}
#endif
    stats1[9]++;
#ifdef FILL
    Fill z0{id};
    for(int l=0;l<nt;l++){
       auto [u,i,j,v,w,a,b,d]=t[l];
       Simplex s;
       s.add(0,0);s.add(1,U[u]);s.add(i+2,q[i]->v[v]);s.add(j+2,q[j]->v[a]);z0.add_tet(s);
    }
    z0.run();
#endif
#ifdef EXTRA
    Extra E{g,q,z};E.run();
#endif
    if(stats1[9]<=3||stats1[9]==290||stats1[9]==1400||stats1[9]==500||stats1[9]%10000==0){
       cout<<"escape "<<stats1[9]<<" ";for(int i=0;i<4;i++)cout<<id[i]<<" ";cout<<"t "<<nt<<" m "<<g.m<<endl;
       for(auto s:q)cout<<s->v<<" / "<<s->w<<endl;
       for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)cout<<i<<j<<" "<<z[i][j]<<endl;
    }
 }
 void combine(int i){
    if(i==big){evaluate();return;}
    int h=order[i];
    int l=nt;
    for(const auto &a:opt[h]){
       int sizes[4][4];
       for(int f=0;f<4;f++)for(int g=f+1;g<4;g++)sizes[f][g]=z[f][g].n;
       bool ok=true;
       for(int j=0;j<a.n;j++){
          int v=j,w=(j+1)%a.n;
          if(a.site[v]>a.site[w])swap(v,w);
          int f=a.site[v],g=a.site[w];
          int d=q[g]->v[a.v[w]]-q[f]->v[a.v[v]];
          auto &G=z[f][g];
          int m=find(G.begin(),G.end(),d)-G.begin();
          if(m==G.n){
             if(G.n>=big||!addable(G,d)){ok=false;break;}
             G[G.n++]=d;
          }
          t[nt++]={h,f,g,a.v[v],a.w[v],a.v[w],a.w[w],m};
       }
       selected[i]=&a;if(ok)combine(i+1);
       nt=l;
       for(int f=0;f<4;f++)for(int g=f+1;g<4;g++)z[f][g].n=sizes[f][g];
    }
 }
 void solve(){
    if(!planar())return;stats1[10]++;
    I64 tot=1;
    for(int i=0;i<big;i++){
       if(!generate(i))return;
       tot*=opt[i].size();
    }
    stats1[6]++;
    stats1[7]+=tot;
    sort(order,order+big,[&](int i,int j){return opt[i].size()<opt[j].size();});
    combine(0);
 }
};
