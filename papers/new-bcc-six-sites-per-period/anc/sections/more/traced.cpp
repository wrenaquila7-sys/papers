#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using U=uint64_t;
constexpr int N=ORDER,Q=1<<N,RR=(N-2)*(N-2);
static_assert(N==7||N==8);
#include "minors.h"
int e(int i,int j){return min(i,j)*N+max(i,j);}
U edge(int i,int j){return U(1)<<e(i,j);}
U rim,diags[Q],allpairs[Q],twice;
int count_f[Q],sig[Q],weight[N*N],third[N][N];
long long stats[30][10];
int R;
vector<int> quads,chosen;
int low(unsigned x){return countr_zero(x);}
struct Star{
 U inside=0;vector<int> faces;
};
vector<Star> opts[N];
int face(int i,int j,int k){return (1<<i)+(1<<j)+(1<<k);}
bool opp[N][Q];
int stepord[N],perm[2*N][Q];
#include "add.h"
#include "base.h"
#include "links.h"
void check(U mark){
 U D=rim|mark|twice;
 int kmin[N*N]={};
 for(int f=0;f<Q;f++)if(count_f[f]){
    int n=count_f[f]/2+sig[f],l=popcount(D&allpairs[f]);
    assert(!(count_f[f]&1));
    if(n>max(1,l))return;
    if(n==3||(n==2&&l<3))for(U z=allpairs[f];z;z&=z-1)kmin[countr_zero(z)]++;
 }
 stats[R][4]++;
 int s=N+popcount(mark),T=s+R,B=s*1024;
 Entry a[N][N]={};
 int sum=s;
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
    U h=edge(i,j);
    int w=weight[e(i,j)]+4*bool(h&(rim|mark));
    if(!w)continue;
    if(w<3)return;
    if(D&h){
       int k=h&rim?2+(third[i][j]!=third[j][i]):3;
       k=max(k,kmin[e(i,j)]+(bool(h&(rim|mark))));
       if(w<2*k)return;
       B+=1024*k*(w-k)/w;
    }
    if(i){a[i-1][i-1].a+=w;a[i-1][j-1].a-=w;}
    a[j-1][j-1].a+=w;sum+=w;
 }
 assert(sum==6*T);stats[R][5]++;
 for(int i=0;i<N-2;i++)a[i][i+1].b=1;
 I p=I(500)*T*T*T*1024,q=I(27)*RR*B;
 V t=(p+q-1)/q,u;
 Entry q0[N][N];memcpy(q0,a,sizeof a);
 if(minors(q0,N-1,t,u)>0)return;
 stats[R][6]++;
 Entry a0[N][N];memcpy(a0,a,sizeof a);
 if(extra(a0,D,16*T,B,true))return;

 stats[R][7]++;
 if(stats[R][7]<=10){
    cout<<"bad "<<R<<" "<<T<<" "<<B<<" ";
    for(int z:chosen)cout<<z<<" ";
    cout<<mark<<" "<<twice<<endl;
 }
}
void select_stars(int pos,U mark){
 if(pos==N){stats[R][3]++;check(mark);return;}
 int i=stepord[pos];
 for(auto&v:opts[i]){
    if(v.inside&(mark|twice))continue;
    for(int f:v.faces){
       int j=low(f^(1<<i)),k=low(f^(1<<i)^(1<<j));
       if(edge(i,j)&rim)third[i][j]=k;
       if(edge(i,k)&rim)third[i][k]=j;
       opp[i][f]=true;sig[f]++;weight[e(j,k)]++;
    }
    select_stars(pos+1,mark|v.inside);
    for(int f:v.faces){
       int j=low(f^(1<<i)),k=low(f^(1<<i)^(1<<j));
       opp[i][f]=false;sig[f]--;weight[e(j,k)]--;
    }
 }
}
bool canonical(){
   vector<int> p=chosen;sort(p.begin(),p.end());
   for(int z=1;z<2*N;z++){
      vector<int> t;for(auto h:p)t.push_back(perm[z][h]);
      sort(t.begin(),t.end());if(t<p)return false;
   }
   return true;
}
void test(U h,U d,U a){
 stats[R][1]++;
 if(a!=(rim|h)||!canonical())return;
 stats[R][2]++;
 twice=d;
 fill(weight,weight+N*N,0);fill(count_f,count_f+Q,0);
 for(int m:chosen){
    for(int u=m;u;u&=u-1)if(++count_f[m^(u&-u)]>6)return;
    for(U z=allpairs[m];z;z&=z-1)weight[countr_zero(z)]++;
 }
 if(!assoc.pass()||basic_test(h,d))return;
 for(int i=0;i<N;i++){
    opts[i].clear();stepord[i]=i;
    int adj=0;
    for(int j=0;j<N;j++)if((h^d)&edge(i,j))adj|=1<<j;
    for(int x=adj;;x=(x-1)&adj){
       Star s;int a=(i+1)%N;bool ok=true;
       for(int l=2;l<N;l++){
          int b=(i+l)%N;if(l!=N-1&&!(x>>b&1))continue;
          int f=face(i,a,b);
          if(!count_f[f]){ok=false;break;}
          s.faces.push_back(f);if(l!=N-1)s.inside|=edge(i,b);a=b;
       }
       if(ok){U bits=assoc.usable;for(int f:s.faces)bits&=assoc.has[f];if(bits)opts[i].push_back(s);}
       if(!x)break;
    }
 }
 sort(stepord,stepord+N,[](int i,int j){return opts[i].size()<opts[j].size();});
 select_stars(0,0);
}
void go(int l,int left,U h,U d,U a){
 if(!left){test(h,d,a);return;}
 if(popcount(a&~(h|rim))>2*left)return;
 if(popcount(a)>N+R-popcount(d))return;
 for(int i=l;i<(int)quads.size();i++){
    int m=quads[i];if(d&diags[m])continue;
    chosen.push_back(m);chosen.push_back(m);
    go(i,left-1,h|diags[m],d|(h&diags[m]),a|allpairs[m]);
    chosen.pop_back();chosen.pop_back();
 }
}
void start(){
 int S=chosen.size();if(S>R||(R-S)%2)return;
 U h=0,d=0,a=0,mid=0;
 for(int m:chosen){
    U x=diags[m];a|=allpairs[m];
    if(x&d)return;
    U t=mid&x;
    mid^=x;
    d|=h&t;h|=t;
 }
 assert(!mid);
 stats[R][0]++;
 go(0,(R-S)/2,h,d,a);
}
void run(){
 chosen.clear();start();
 if(N==8){
    for(int u=0;u<Q;u++)if(popcount(unsigned(u))==5){
       chosen.clear();for(int l=u;l;l&=l-1)chosen.push_back(u^(l&-l));
       start();
    }
 }else{
    vector<U> gen;
    for(int u=0;u<Q;u++)if((u&1)&&popcount(unsigned(u))==5){
       U add=0;
       for(int l=u;l;l&=l-1){
          int p=find(quads.begin(),quads.end(),u^(l&-l))-quads.begin();
          add|=U(1)<<p;
       }
       gen.push_back(add);
    }
    assert(gen.size()==15);
    for(int i=1;i<(1<<gen.size());i++){
       U mask=0;
       for(int y=i;y;y&=y-1)mask^=gen[low(y)];
       if(popcount(mask)>R)continue;
       chosen.clear();for(U z=mask;z;z&=z-1)chosen.push_back(quads[countr_zero(z)]);
       start();
    }
 }
}
int main(int argc,char**argv){
 assert(argc==2);R=atoi(argv[1]);assert(R>0&&R<30);
 for(int i=0;i<N;i++)rim|=edge(i,(i+1)%N);
 for(int m=0;m<Q;m++){
    vector<int> v;
    for(int i=0;i<N;i++)if(m>>i&1){
       for(int j:v)allpairs[m]|=edge(i,j);
       v.push_back(i);
       for(int z=0;z<2*N;z++)perm[z][m]|=1<<((z+N+(z>=N?-i:i))%N);
    }
    if(v.size()==4){
       quads.push_back(m);diags[m]=edge(v[0],v[2])|edge(v[1],v[3]);
    }
 }
 assoc.init();run();cout<<N<<" "<<R;for(auto x:stats[R])cout<<" "<<x;
 cout<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
 for(int i=1;i<=108;i++)if(solves[i])cout<<i<<" solves "<<solves[i]<<endl;
 cout<<"initial "<<immediate<<" possible "<<assoc.survivors<<endl;assert(!stats[R][7]);
}
