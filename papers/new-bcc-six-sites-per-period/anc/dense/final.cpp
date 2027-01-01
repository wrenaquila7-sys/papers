#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions needed
#endif
using M=unsigned;
int wt(M x){return popcount(x);}
int dot(int x,int y){return wt(x&y)&1;}
int plane[8],tr[8][8][8][8];
// 0 encodes the line 0,1 and the unique block with fewer than three labels.
int labels(int a,int s){
    if(!a)return 3;
    int m=0;for(int x=1;x<8;x++)if(!dot(a,x))m|=1<<(s^x);
    return m;
}
bool independent(int a,int b,int c){
    return a&&b&&c&&a!=b&&b!=c&&c!=a&&(a^b^c);
}
struct Sym{int pt[8]{},dual[8]{};};
vector<Sym> group;
void init(){
 for(int a=0;a<8;a++)plane[a]=labels(a,0);
 for(int a=0;a<8;a++)for(int b=1;b<8;b++)for(int c=1;c<8;c++)for(int r=0;r<8;r++){
    if(b==c&&(a?a==b:!dot(1,b)))continue;
    for(int x=0;x<8;x++)if(plane[a]>>x&1)
    for(int y=0;y<8;y++)if(plane[b]>>y&1)
       tr[a][b][c][r]+=plane[c]>>(r^x^y)&1;
 }
 for(int i=1;i<8;i++)for(int j=1;j<8;j++)for(int k=1;k<8;k++)if(independent(i,j,k)){
    Sym g;
    for(int x=0;x<8;x++)g.pt[x]=(x&1?i:0)^(x&2?j:0)^(x&4?k:0);
    for(int h=1;h<8;h++)for(int l=1;l<8;l++){
       if(dot(h,1)==dot(l,i)&&dot(h,2)==dot(l,j)&&dot(h,4)==dot(l,k))g.dual[h]=l;
    }
    group.push_back(g);
 }
 assert(group.size()==168);
}
struct Edge{
 int a=0,s=0,m=0,q[3]={},n=0;
 void set(int h,int r){
    a=h;s=r;m=labels(h,r);
    n=0;for(int x=0;x<8;x++)if(m>>x&1)q[n++]=x;
 }
};
Edge E[6][6];
long long stats[6][6],num[6][6],quads,total,ok;
int T;
bool same(int i,int j){return (i==0||i==1||i==5)==(j==0||j==1||j==5);}
int need[6][6][6][6],face[6][6][6];
void counts(){
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){
    face[i][j][k]=T==39?4-(same(i,j)&&same(i,k)):4-(!i&&j==1);
    for(int l=k+1;l<6;l++){
       int mask=63-(1<<i)-(1<<j)-(1<<k)-(1<<l);
       int x=countr_zero((M)mask),y=countr_zero((M)mask&(mask-1));
       need[i][j][k][l]=T==39?3-same(x,y):2+(x<2&&y>=2);
    }
 }
}
int counts4(int i,int j,int k,int l){
   int n=0;auto &e=E[i][j],&f=E[i][k],&g=E[i][l];
   for(int h=0;h<e.n;h++)for(int t=0;t<f.n;t++){
      if(!(E[j][k].m>>(e.q[h]^f.q[t])&1))continue;
      for(int u=0;u<g.n;u++){
         n+= (E[j][l].m>>(e.q[h]^g.q[u]) & E[k][l].m>>(f.q[t]^g.q[u]) & 1);
      }
   }
   return n;
}
bool test(int i,int j){
 auto &e=E[i][j];
 for(int h=0;h<i;h++){
    auto &a=E[h][i],&b=E[h][j];
    if(tr[a.a][b.a][e.a][a.s^b.s^e.s]<face[h][i][j])return false;
 }
 for(int g=0;g<i;g++)for(int h=g+1;h<i;h++)
    if(counts4(g,h,i,j)<need[g][h][i][j])return false;
 return true;
}
bool normal(int i,int j,int a){
 if(j!=5)return true;
 int r[4];int t=0;
 for(int s=0;s<5;s++)if(s!=i)r[t++]=s;
 for(int v=1;v<4;v++){
    int x=E[r[0]][r[v]].a,y=0;
    for(int p=1;p<4;p++)for(int q=p+1;q<4;q++)if(p!=v&&q!=v)y=E[r[p]][r[q]].a;
    if(x){if(independent(x,y,a))return false;}
    else if(y!=a&&(dot(1,y)||dot(1,a)))return false;
 }
 return true;
}
#include "demand.h"
#include "core.h"
using LL=long long;
#include "lift.h"
#include "select.h"
void done(){
    total++;
    Core c;if(!c.run())return;ok++;
    Selection sl(c);sl.go();
    if(ok<=3||ok%100000==0){
       cout<<"candidate "<<total<<" ";
       for(int j=1;j<6;j++)for(int i=0;i<j;i++)cout<<E[i][j].a<<E[i][j].s<<" ";
       cout<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
}
void go(int i,int j,const vector<int>&stab){
 num[i][j]++;
 for(int h=1;h<8;h++){
    if(!(allowed[i][j]>>h&1)||!normal(i,j,h))continue;
    for(int r=0;r<(i?8:1);r++){
       E[i][j].set(h,r);
       if(!test(i,j))continue;
       bool b=true;
       vector<int> nxt;
       for(int l:stab){
          int x=group[l].dual[h],y=group[l].pt[r];
          if(x<h||(x==h&&y<r)){b=false;break;}
          if(x==h&&y==r&&l)nxt.push_back(l);
       }
       if(!b)continue;
       Restore restore;if(!restore.push(i,j))continue;
       stats[i][j]++;
       if(i+1<j)go(i+1,j,nxt);
       else if(j<5)go(0,j+1,nxt);
       else done();
    }
 }
}
int main(int argc,char**argv){
  assert(argc==2);
  T=atoi(argv[1]);assert(T==38||T==39);
  init();counts();setup();
  E[0][1].set(T==39?1:0,0);
  vector<int> s;
  for(int i=0;i<(int)group.size();i++)if(T==39?group[i].dual[1]==1:group[i].pt[1]==1)s.push_back(i);
  assert(s.size()==24);
  go(0,2,s);
  for(int j=2;j<6;j++)for(int i=0;i<j;i++)cout<<i<<j<<" "<<num[i][j]<<" -> "<<stats[i][j]<<endl;
  cout<<"lifts ";for(LL t:liftstat)cout<<t<<" ";cout<<endl;
  assert(liftstat[2]==full&&!liftstat[3]&&!liftstat[4]);
  assert(full==(T==38?876:3036));
  cout<<"total "<<total<<" core "<<ok<<" visited "<<visited<<" full "<<full<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
