#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using U=uint64_t;
constexpr int N=7;
#include "minors.h"
int e(int i,int j){return min(i,j)*7+max(i,j);}
U edge(int i,int j){return U(1)<<e(i,j);}
U rim,diags[128],allpairs[128];
int cap[128],sz[128],count_f[128],sig[128],weight[49],third[7][7];
int stat[10][8],R;
vector<int> quads,chosen;
int low(unsigned x){return countr_zero(x);}
struct Star{
   U inside;
   vector<int> faces;
};
vector<Star> opts[7];
int face(int i,int j,int k){return (1<<i)+(1<<j)+(1<<k);}
double worst=1;
bool opp[7][128];
#include "add.h"
#include "path.h"
void check(U mark){
   U D=rim|mark;
   for(int f=0;f<128;f++)if(count_f[f]){
      assert(!(count_f[f]&1));
      if(count_f[f]/2+sig[f]>max(1,popcount(D&allpairs[f])))return;
   }
   stat[R][4]++;
   int s=7+popcount(mark),T=s+R;
   int B=s*1024;
   Entry a[N][N]={};
   int sum=s;
   for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
      U h=edge(i,j);int w=weight[e(i,j)]+4*bool(h&D);
      if(!w)continue;
      if(w<3)return;
      if(D&h){
          int k=h&rim?2+(third[i][j]!=third[j][i]):3;
          if(w<2*k)return;
          B+=1024*k*(w-k)/w;
      }
      if(i){a[i-1][i-1].a+=w;a[i-1][j-1].a-=w;}
      a[j-1][j-1].a+=w;sum+=w;
   }
   assert(sum==6*T);
   stat[R][5]++;
   for(int i=0;i<5;i++)a[i][i+1].b=1;
   I p=I(500)*T*T*T*1024,q=I(27)*25*B;
   V t=(p+q-1)/q,u;
   Entry q0[7][7];memcpy(q0,a,sizeof a);V y=minors(q0,6,t,u);if(y<=0){Entry copy[7][7];memcpy(copy,a,sizeof a);if(extra(copy,D,16*T,B,true))return;}
   if(y<=0){
      stat[R][6]++;
      if(stat[R][6]<10){
        cout<<"bad "<<R<<" "<<T<<" "<<y<<" "<<B<<" ";
        for(int z:chosen)cout<<z<<" ";
        cout<<mark<<endl;
      }
   }
}
void select_stars(int i,U mark){
   if(i==7){stat[R][3]++;check(mark);return;}
   for(auto&v:opts[i]){
      if(v.inside&mark)continue;
      for(int f:v.faces){
         int j=low(f^(1<<i)),k=low(f^(1<<i)^(1<<j));
         if(edge(i,j)&rim)third[i][j]=k;
         if(edge(i,k)&rim)third[i][k]=j;
         opp[i][f]=true;sig[f]++;weight[e(j,k)]++;
      }
      select_stars(i+1,mark|v.inside);
      for(int f:v.faces){
         int j=low(f^(1<<i)),k=low(f^(1<<i)^(1<<j));
         opp[i][f]=false;sig[f]--;weight[e(j,k)]--;
      }
   }
}
void test(U h){
   stat[R][1]++;
   U a=0;
   for(int c:chosen)a|=allpairs[c];
   if(a!=(rim|h))return;
   stat[R][2]++;
   fill(weight,weight+49,0);fill(count_f,count_f+128,0);
   for(int m:chosen){
      for(int u=m;u;u&=u-1)count_f[m^(u&-u)]++;
      for(U z=allpairs[m];z;z&=z-1)weight[countr_zero(z)]++;
   }
   for(int i=0;i<7;i++){
      opts[i].clear();
      int adj=0;
      for(int j=0;j<7;j++)if(h&edge(i,j))adj|=1<<j;
      for(int x=adj;;x=(x-1)&adj){
         Star s{};int a=(i+1)%7;bool ok=true;
         for(int l=2;l<=6;l++){
            int b=(i+l)%7;if(l!=6&&!(x>>b&1))continue;
            int f=face(i,a,b);
            if(!count_f[f]){ok=false;break;}
            s.faces.push_back(f);if(l!=6)s.inside|=edge(i,b);a=b;
         }
         if(ok)opts[i].push_back(s);
         if(!x)break;
      }
   }
   select_stars(0,0);
}
void go(int l,int left,U h){
   if(!left){test(h);return;}
   for(int i=l;i<(int)quads.size();i++){
      int m=quads[i];if(h&diags[m])continue;
      chosen.push_back(m);chosen.push_back(m);
      go(i+1,left-1,h|diags[m]);
      chosen.pop_back();chosen.pop_back();
   }
}
int main(){
 for(int i=0;i<7;i++)rim|=edge(i,(i+1)%7);
 for(int m=0;m<128;m++){
    vector<int> v;
    for(int i=0;i<7;i++)if(m>>i&1){
       for(int j:v)allpairs[m]|=edge(i,j);
       v.push_back(i);
    }
    if(v.size()==4){
       quads.push_back(m);
       diags[m]=edge(v[0],v[2])|edge(v[1],v[3]);
    }
 }
 R=8;go(0,4,0);
 R=9;
 for(int z=0;z<128;z++)if(popcount(unsigned(z))==5){
    U d=0;chosen.clear();
    for(int i=0;i<7;i++)if(z>>i&1){
       int m=z^(1<<i);chosen.push_back(m);d|=diags[m];
    }
    assert(popcount(d)==5);go(0,2,d);
 }
 for(int r:{8,9}){cout<<r;for(int i:stat[r])cout<<" "<<i;cout<<endl;}
  cout<<"routes "<<counts[0]<<" "<<counts[1]<<" "<<steps<<" "<<walks<<endl;for(int i=1;i<=56;i++)if(solves[i])cout<<i<<" solves "<<solves[i]<<endl;
 assert(stat[8][6]+stat[9][6]==0);
}
