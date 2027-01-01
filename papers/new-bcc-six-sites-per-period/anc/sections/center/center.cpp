#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using U=uint64_t;
constexpr int N=8,Q=1<<N,RR=49;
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
U slit; bool active;
void check(U mark){
 U D=rim|mark|twice|slit;
 int kmin[N*N]={};
 for(int f=0;f<Q;f++)if(count_f[f]){
    int n=count_f[f]/2+sig[f],l=popcount(D&allpairs[f]);
    assert(!(count_f[f]&1));
    if(n>max(1,l))return;
    if(n==3||(n==2&&l<3))for(U z=allpairs[f];z;z&=z-1)kmin[countr_zero(z)]++;
 }
 stats[R][4]++;
 int s=N-1+popcount(mark)+2*bool(slit),T=s+R,B=s*1024;
 Entry a[N][N]={};
 int sum=s;
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
    U h=edge(i,j);
    int w=weight[e(i,j)]+4*bool(h&(rim|mark))+8*bool(h&slit);
    if(!w)continue;
    if(w<3)return;
    if(D&h){
       int k=h&rim?2+(third[i][j]!=third[j][i]):3;
       k=max(k,kmin[e(i,j)]+(h&slit?2:bool(h&(rim|mark))));
       if(w<2*k)return;
       B+=1024*k*(w-k)/w;
    }
    if(i){a[i-1][i-1].a+=w;a[i-1][j-1].a-=w;}
    a[j-1][j-1].a+=w;sum+=w;
 }
 assert(sum==6*T);stats[R][5]++;
 for(int i=0;i<N-3;i++)a[i][i+1].b=1;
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
    cout<<mark<<" "<<slit<<" "<<twice<<endl;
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
#include "stars.h"
