#include "star.h"
struct Complete{
  Orbit &o;
  M DD;
  int T,R;
  const int *r;
  int ns[90]={},n[90]={},deg[40]={},lo[40]={};
  int qval[80]={},caps[90]={};
  long long total=0;
  struct Quad{
    int idx,missing,capacity;
    int f[4];
  };
  vector<Quad> quads;
  int cap[5]={},need[5]={},rest[90]={};
  bool init(){
      for(int i=0;i<o.faces.size();i++)caps[i]=max(1,pop(DD&o.faces[i]));
      for(int i=0;i<5;i++)need[i]=r[i];
      for(int j=0;j<o.cliques.size();j++){
          M c=o.cliques[j];int i=0;while(c&at[i])i++;
          if(!r[i])continue;
          int z[5]={0,1,2,3,4};int k=4;
          FOR(e,c&~DD){
             int h=z[a[idx(e)]],l=z[b[idx(e)]];
             if(h!=l){
               k--;for(int &j:z)if(j==h)j=l;
             }
          }
          Quad q{j,i,min(r[i],k)};
          int l=0;
          for(int h=0;h<o.faces.size();h++)if(!(o.faces[h]&~c)){
            q.f[l++]=h;
            q.capacity=min(q.capacity,2*caps[h]);
          }
          assert(l==4);
          cap[i]+=q.capacity;
          quads.push_back(q);
      }
      for(int i=0;i<5;i++)if(cap[i]<r[i])return false;
      sort(quads.begin(),quads.end(),[&](const Quad&x,const Quad&y){
         return make_pair(cap[x.missing]-r[x.missing],x.missing)<make_pair(cap[y.missing]-r[y.missing],y.missing);
      });
      for(auto &q:quads)for(int i:q.f)rest[i]++;
      return true;
  }
  void log(const char *type){
      cout<<type<<" "<<wid<<" "<<o.E<<" "<<o.U<<" "<<o.wall<<" "<<DD<<" "<<T<<" "<<R<<" ";
      for(int i=0;i<5;i++)cout<<o.S[i]<<" ";cout<<"/ ";
      for(int i=0;i<o.faces.size();i++)cout<<ns[i]<<" ";cout<<"/ ";
      for(int i=0;i<o.cliques.size();i++)cout<<qval[i]<<" ";
      cout<<endl;
  }
  void test(){
      result[15]++;
      FOR(f,o.E){
         int j=idx(f);
         deg[j]=2*(int(!!(o.U&f))+!!(o.wall&f));
         lo[j]=deg[j]/2;
      }
      for(int i=0;i<o.faces.size();i++){
         int v=ns[i]+n[i]/2;if(!v)continue;
         M g=o.faces[i];
         FOR(f,g)deg[idx(f)]+=v;
         if(v==3||(v==2&&(g&~DD)))FOR(f,g&DD)lo[idx(f)]++;
      }
      int H=1024;
      int beta=o.seams*H;
      int sum=o.seams;
      FOR(f,o.E){
         int j=idx(f);int d=deg[j];
         sum+=d;
         if(d<3)return;
         if(f&DD){
            int k=max(3,lo[j]);
            if(2*k>d)return;
            beta+=k*(d-k)*H/d;
         }
      }
      assert(sum==6*T);
      result[16]++;
      Matrix A{4};
      FOR(f,o.E){
         int j=idx(f);A.put(a[j],b[j],dx[j]+64*dy[j],deg[j]);
      }
      A.g[6][6]=beta;
      A.cost=16*T;
      bool eq=false;
      if(A.check(&eq,H)){
         if(eq){assert(T==30);if(result[17]++<10)log("EQUAL");}
         return;
      }
      // Add copies of h^2 <= 4, and if needed some projected edge bounds.
      for(int pass=0;pass<2;pass++){
         if(pass){
            int extra[40]={};
            extra[1]=5;extra[5]=2;extra[10]=2;extra[18]=7;extra[21]=2;extra[29]=5;
            FOR(f,o.E){
               int j=idx(f);
               A.put(a[j],b[j],dx[j]+64*dy[j],extra[j]);
               A.cost+=4*extra[j];
            }
         }
         for(int z=0;z<=64;z++){
            Matrix H2=A;
            H2.cost+=4*z;H2.g[6][6]+=z*H;
            if(H2.check(nullptr,H)){
               result[19+pass]++;
               log(pass?"EXTRA":"HEIGHT");
               return;
            }
         }
      }
      log("FAIL");exit(3);
  }
  void rec(int i){
     result[14]++;
     if(i==quads.size()){test();return;}
     auto &q=quads[i];
     int h=q.missing;
     cap[h]-=q.capacity;
     int m=max(0,need[h]-cap[h]),M=min(q.capacity,need[h]);
     int parity=-1;
     for(int t:q.f){
        rest[t]--;
        if(!rest[t]){
           if(parity>=0&&parity!=(n[t]&1))M=-1;
           parity=n[t]&1;
        }
        M=min(M,2*(caps[t]-ns[t])-n[t]);
     }
     if(parity>=0&&(m&1)!=parity)m++;
     for(int x=m;x<=M;x+=1+(parity>=0)){
        qval[q.idx]=x;
        need[h]-=x;
        for(int t:q.f)n[t]+=x;
        rec(i+1);
        for(int t:q.f)n[t]-=x;
        need[h]+=x;
     }
     for(int t:q.f)rest[t]++;
     cap[h]+=q.capacity;
  }
  void cycles(int i){
     if(i==5){result[13]++;rec(0);return;}
     for(const auto &c:o.opts[i]->cycles){
        bool ok=true;
        for(int j=0;j<c.n;j++){
           int t=c.face[j];ns[t]++;
           if(ns[t]>caps[t])ok=false;
        }
        if(ok)cycles(i+1);
        for(int j=0;j<c.n;j++)ns[c.face[j]]--;
     }
  }
};
void Orbit::terminal(M DD,int T,int R,int*r){
   int cap[5]={};
   for(auto q:cliques){
      int i=0;while(q&at[i])i++;
      int z[5]={0,1,2,3,4},k=4;
      FOR(e,q&~DD){
          int h=z[a[idx(e)]],l=z[b[idx(e)]];
          if(h!=l){k--;for(int &j:z)if(j==h)j=l;}
      }
      cap[i]+=k;
   }
   for(int i=0;i<5;i++)if(cap[i]<r[i])return;
   result[10]++;
   if(dual(E,U,DD))return;
   result[11]++;
   Complete z{*this,DD,T,R,r};
   if(!z.init())return;
   result[12]++;z.cycles(0);
}
int main(int argc,char**argv){
   assert(argc==2);
   drive(argc,argv);
   assert(result[0] && result[16] && !result[18]);
   cout<<"PASS "<<result[0]<<" graphs, "<<result[16]<<" final comparisons, "<<result[17]<<" tight."<<endl;
}
