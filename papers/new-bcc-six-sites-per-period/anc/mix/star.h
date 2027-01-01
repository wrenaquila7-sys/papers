#include "head.h"
#include "topology.h"
#include "needs.h"
using L=long long;
L result[40],histo[50],en[20];
void report(){
  cout<<"progress ";for(int i=0;i<22;i++)cout<<result[i]<<" ";cout<<" oracle "<<queries<<" it "<<its<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
int choice[5][3][2];
struct Orbit{
  M E,walls=0;
  vector<M> faces,cliques;
  int fIndex[40][40];
  M adj[40]={};
  int forced=0;
  struct Test{Demand d;};
  vector<Test> req[5];
  unordered_map<M,bool> cache;
  bool fail(M u){
     auto it=cache.find(u);
     if(it!=cache.end())return it->second;
     return cache[u]=dual(E,u,0);
  }
  Orbit(M e):E(e){}
  bool init_local(){
     walls=E;
     for(M q:quad)if(!(q&~E))walls&=~q,cliques.push_back(q);
     for(M t:tri)if(!(t&~E)){
        FOR(f,t){
           adj[idx(f)]|=t^f;
           FOR(g,t^f)fIndex[idx(f)][idx(g)]=faces.size();
        }
        faces.push_back(t);
     }
     for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int k=j+1;k<5;k++){
        M h=(at[i]&at[j])|(at[i]&at[k])|(at[k]&at[j]);
        Restrict r;
        if(!r.load(h&E,4*pnum[i][j],4*pnum[i][k],4*pnum[j][k]))return false;
        if(r.requirement){
           if(dir[r.opp][(E>>(4*r.opp))&15]!=r.requirement)return false;
           walls|=E&block[r.opp];
        }
     }
     assert(faces.size()<=90 && cliques.size()<=80);
     if(fail(walls))return false;
     for(int i=0;i<5;i++){
        if(walls&at[i])forced|=1<<i;
        for(int p=0;p<10;p++)if(!(at[i]&block[p])){
           int q=-1;
           for(int j=0;j<10;j++)if(!(block[j]&(at[i]|at[a[p*4]]|at[b[p*4]])))q=j;
           assert(q>=0);
           int s=dir[p][(E>>(4*p))&15],t=dir[q][(E>>(4*q))&15];
           if(s&&t&&(s<0||s!=t)){
              forced|=1<<i;
              auto &d=req[i].emplace_back();
              load_demand(p,i,E,E,d.d);
              if(!d.d.admits(E))return false;
           }
        }
     }
     return true;
  }
  struct Cycle{
     M m=0;
     int n=0,face[8];
  } cand[5];
  struct Option{
     M m;
     vector<Cycle> cycles;
  };
  vector<Option> opt[5];
  map<M,int> index;
  void rec(int i,int h,int j,M use,M rest,Cycle z){
     if(z.n>=3&&(adj[j]&B(h))&&!(walls&at[i]&~use)){
         int &v=index[use];
         if(v==0){
            bool good=true;
            for(auto &u:req[i])if(!u.d.admits(use)){good=false;break;}
            if(good&&!fail(use|walls)){
               opt[i].push_back({use,{}});
               v=opt[i].size();
            }else v=-1;
         }
         if(v>0){
            z.face[z.n-1]=fIndex[h][j];
            if(z.face[0]<z.face[z.n-1])opt[i][v-1].cycles.push_back(z);
         }
     }
     if(z.n==8)return;
     FOR(f,adj[j]&rest){
        if(pop(use&block[idx(f)/4])>=2)continue;
        Cycle g=z;g.face[g.n-1]=fIndex[j][idx(f)];g.n++;
        rec(i,h,idx(f),use|f,rest^f,g);
     }
  }
  int order[5],vert=0,seams=0;
  Option *opts[5];
  M S[5]={};int v[5]={},d[5]={};
  M U=0,wall=0,D=0;
  int sface[90]={},ptr=0;
  void terminal(M DD,int T,int R,int *r);
  void lift(M DD){
     int T=pop(E)+pop(DD)+vert-5;
     int R=T-seams;
     if(T<28||R<=0)return;
     int r[5];
     for(int i=0;i<5;i++){
        int lambda=pop(E&at[i])+pop(DD&at[i])-pop(U&at[i])-pop(wall&at[i]);
        r[i]=R+4-4*v[i]-2*lambda;
        if(r[i]<0)return;
     }
     result[9]++;
     terminal(DD,T,R,r);
  }
#include "bounds.h"
  void lifts(){
     result[6]++;
     M possible=0;
     FOR(g,E&~U)if(!dual(E,U,g))possible|=g;
     if(!narrow(possible))return;
     int t=pop(E)+pop(U)+pop(possible)+vert-5;
     if(t<28||t<=seams)return;
     result[7]++;
     histo[pop(possible)]++;
     if(ptr)cout<<"opts "<<wid<<" "<<E<<" "<<U<<" "<<wall<<" "<<possible<<endl;
     for(M h=possible;;h=(h-1)&possible){
        result[8]++;
        lift(U|h);
        if(!h)break;
     }
  }
  void combine(int pos,M u,M e){
     if(pos==5){
        if(!u)return;
        U=u;wall=e;
        lifts();
        return;
     }
     int i=order[pos];
     for(auto &o:opt[i]){
        M n=u|o.m;
        if(fail(n|walls))continue;
        M g=e|(o.m&u);
        bool ok=true;
        for(M h:block)if(pop(g&h)==2){
           // The complementary projected graph is in strips, so its periods are parallel.
           int x=a[idx(h)],y=b[idx(h)];
           int l=idx(h&g),r=idx((h&g)^B(l));
           P2 p=dif(l,r);
           for(M t:block)if(!(t&(at[x]|at[y]))&&pop(t&E)>=2){
              int k=idx(t&E);
              FOR(j,t&E)if(cross(p,dif(k,idx(j))))ok=false;
           }
        }
        if(!ok)continue;
        result[4]++;
        opts[i]=&o;
        S[i]=o.m;v[i]=!!o.m;d[i]=pop(o.m);
        vert+=v[i];seams+=d[i];combine(pos+1,n,g);seams-=d[i];vert-=v[i];
     }
  }
  void run(){
     result[0]++;
     if(!init_local())return;
     result[1]++;
     M allow=0;
     FOR(e,E)if(!fail(walls|e))allow|=e;
     for(int i=0;i<5;i++)if(forced>>i&1){
        if(pop(allow&at[i])<(req[i].empty()?3:4))return;
        for(auto &t:req[i])if(!t.d.admits(allow))return;
     }
     result[2]++;
     for(int i=0;i<5;i++){
        order[i]=i;index.clear();
        if(!(forced>>i&1))opt[i].push_back({0,{Cycle{}}});
        M rest=allow&at[i];
        FOR(f,rest){
           rest^=f;
           rec(i,idx(f),idx(f),f,rest,Cycle{0,1});
        }
        if(opt[i].empty())return;
        for(auto &o:opt[i])assert(!o.cycles.empty());
     }
     result[3]++;
     sort(order,order+5,[&](int i,int j){return opt[i].size()<opt[j].size();});
     combine(0,0,0);
  }
};
void drive(int argc,char**argv){
 ifstream f(argv[1]);assert(f);int w;M e;wid=-1;
 int i=0;
 while(f>>w>>e){
    assert(0<=w && w<66 && !(e&~all) && e);
    if(w!=wid){
       wid=w;tri.clear();quad.clear();init();make_topology();demand_init();
    }
    Orbit o(e);o.run();
    if(!(++i%500))report();
 }
 assert(f.eof());report();
 for(int i=0;i<40;i++)if(histo[i])cout<<i<<":"<<histo[i]<<" ";cout<<endl;
}
