#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
int n,deg[10],F[10],e[40][2],l;
int w(int a){return popcount(unsigned(a));}
int inv[1009];
bool rigid(int u){
  int p[8][3],a[28][24]={};
  mt19937 gen(183948+u);
  for(auto &v:p)for(auto &x:v)x=gen()%1009;
  int m=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(F[i]>>j&1){
     for(int h=0;h<3;h++){
        int d=p[i][h]-p[j][h];
        a[m][3*i+h]=d;a[m][3*j+h]=-d;
     }
     m++;
  }
  int r=0;
  for(int j=0;j<3*n;j++){
     int i=r;
     for(;i<m;i++)if(a[i][j])break;
     if(i==m)continue;
     swap(a[r],a[i]);
     int v=inv[(1009+a[r][j])%1009];assert(v);
     for(int t=r+1;t<m;t++)if(a[t][j]){
        int c=v*a[t][j]%1009;
        for(int k=j;k<3*n;k++)a[t][k]=(a[t][k]-c*a[r][k])%1009;
        assert(!a[t][j]);
     }
     r++;
  }
  assert(r<=3*n-6);
  return r==3*n-6;
}
int stats[10];
void check(){
  stats[0]++;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    int mask=(1<<n)-1-(1<<i)-(1<<j);
    int x=mask&-mask;
    for(int y=0;x!=y;){
       y=x;
       for(int z=x;z;z&=z-1)x|=F[countr_zero(unsigned(z))]&mask;
    }
    if(x!=mask)return;
  }
  stats[1]++;
  for(int u=0;u<4;u++)if(rigid(u)){stats[2+u]++;return;}
  if(++stats[6]<=5){cout<<"exception ";for(int i=0;i<n;i++)cout<<F[i]<<" ";cout<<endl;}
}
void gen(int at,int m){
  if(at==l){if(m>=3*n-6)check();return;}
  if(m+l-at<3*n-6)return;
  auto [i,j]=e[at];
  bool last=j==n-1;
  int min_i=max(4,i?deg[i-1]:0);
  if(deg[i]+n-j<min_i)return;
  if(!last||deg[i]>=min_i)if(at+1<l||deg[j]>=deg[i])gen(at+1,m);
  F[i]|=1<<j;F[j]|=1<<i;deg[i]++;deg[j]++;
  if(at+1<l||deg[j]>=deg[i])gen(at+1,m+1);
  F[i]^=1<<j;F[j]^=1<<i;deg[i]--;deg[j]--;
}
int main(){
 for(int i=1;i<1009;i++)for(int j=1;j<1009;j++)if(i*j%1009==1)inv[i]=j;
 for(int i=1;i<1009;i++)assert(inv[i]);
 for(n=5;n<=8;n++){
   l=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)e[l][0]=i,e[l++][1]=j;
   fill(stats,stats+10,0);gen(0,0);
   cout<<n;for(int i=0;i<7;i++)cout<<" "<<stats[i];cout<<endl;
   assert(stats[6]==0);
 }
}
